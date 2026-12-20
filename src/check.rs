use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{Stmt, Term};
use crate::interval::{clause_subst, Formula, Lit};

// ----------------------------------------------------------------- values

#[derive(Clone, Default)]
pub struct Env(Vec<(String, Rc<V>)>);

impl Env {
    pub fn lookup(&self, x: &str) -> Option<Rc<V>> {
        self.0.iter().rev().find(|(n, _)| n == x).map(|(_, v)| v.clone())
    }
    pub fn extend(&self, x: &str, v: Rc<V>) -> Env {
        let mut bindings = self.0.clone();
        bindings.push((x.to_owned(), v));
        Env(bindings)
    }
    fn from_binds(bindings: Vec<(String, Rc<V>)>) -> Env {
        Env(bindings)
    }
}

pub enum Elim {
    App(Rc<V>),
    PApp { arg: Rc<V>, left: Rc<V>, right: Rc<V> },
}

impl Clone for Elim {
    fn clone(&self) -> Elim {
        match self {
            Elim::App(a) => Elim::App(a.clone()),
            Elim::PApp { arg, left, right } => Elim::PApp {
                arg: arg.clone(),
                left: left.clone(),
                right: right.clone(),
            },
        }
    }
}

pub enum V {
    Type,
    IUniv,
    SSet,
    Pi { binder: String, dom: Rc<V>, cod: Rc<Term>, env: Env },
    Sigma { binder: String, dom: Rc<V>, cod: Rc<Term>, env: Env },
    PathP { line: Rc<V>, left: Rc<V>, right: Rc<V> },
    Formula(Formula),
    Lam { binder: String, body: Rc<Term>, env: Env },
    Pair(Rc<V>, Rc<V>),
    Sys(Vec<(Rc<V>, Rc<V>)>),
    Neutral { head: String, spine: Vec<Elim> },
}

// ---------------------------------------------------------------- globals

pub struct Rule {
    pub patterns: Vec<Term>,
    pub rhs: Term,
}

pub struct Global {
    pub name: String,
    pub ty: Rc<V>,
    pub value: Option<Rc<V>>,
    pub rules: Vec<Rule>,
    pub builtin: Option<&'static crate::builtins::Builtin>,
}

#[derive(Default)]
pub struct Globals {
    entries: Vec<Global>,
    index: HashMap<String, usize>,
    counter: std::cell::Cell<usize>,
}

impl Globals {
    pub fn with_builtins() -> Globals {
        crate::builtins::install()
    }

    pub fn get(&self, name: &str) -> Option<&Global> {
        self.index.get(name).map(|&i| &self.entries[i])
    }

    pub fn insert(&mut self, g: Global) -> Result<(), String> {
        if self.index.contains_key(&g.name) {
            return Err(format!("duplicate declaration `{}`", g.name));
        }
        self.index.insert(g.name.clone(), self.entries.len());
        self.entries.push(g);
        Ok(())
    }

    pub fn add_rule(&mut self, name: &str, rule: Rule) -> Result<(), String> {
        match self.index.get(name) {
            Some(&i) => {
                self.entries[i].rules.push(rule);
                Ok(())
            }
            None => Err(format!("rule head `{}` is not declared", name)),
        }
    }

    pub fn fresh(&self, hint: &str) -> String {
        let base = hint.split('@').next().unwrap_or(hint);
        let n = self.counter.get();
        self.counter.set(n + 1);
        format!("{}@{}", base, n)
    }
}

// -------------------------------------------------------------- contexts

#[derive(Clone)]
pub struct Local {
    pub surface: String,
    pub unique: String,
    pub ty: Rc<V>,
    pub guard: Option<Rc<V>>,
    pub face_var: bool,
}

#[derive(Clone)]
pub struct Ctx {
    pub env: Env,
    pub locals: Vec<Local>,
    pub faces: Vec<Rc<V>>,
}

impl Ctx {
    pub fn new() -> Ctx {
        Ctx { env: Env::default(), locals: Vec::new(), faces: Vec::new() }
    }

    pub fn assume(&self, phi: Rc<V>) -> Ctx {
        let mut faces = self.faces.clone();
        faces.push(phi);
        Ctx { env: self.env.clone(), locals: self.locals.clone(), faces }
    }

    pub fn bind_value(&self, surface: &str, unique: String, ty: Rc<V>, value: Rc<V>) -> Ctx {
        let mut locals = self.locals.clone();
        locals.push(Local {
            surface: surface.to_string(),
            unique: unique.clone(),
            ty,
            guard: None,
            face_var: false,
        });
        Ctx {
            env: self.env.extend(&unique, value),
            locals,
            faces: self.faces.clone(),
        }
    }

    pub fn rigid(&self, surface: &str, unique: String, ty: Rc<V>) -> Ctx {
        let r = Rc::new(V::Neutral { head: unique.clone(), spine: Vec::new() });
        self.bind_value(surface, unique, ty, r)
    }

    pub fn guard_from(&self, start: usize, phi: &Rc<V>) -> Ctx {
        let mut c = self.clone();
        for l in c.locals.iter_mut().skip(start) {
            l.guard = Some(phi.clone());
        }
        c
    }

    pub fn mark_face_from(&self, start: usize) -> Ctx {
        let mut c = self.clone();
        for l in c.locals.iter_mut().skip(start) {
            l.face_var = true;
        }
        c
    }
}

// ----------------------------------------------------------------- kernel

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sort {
    Type,
    IUniv,
    SSet,
}

impl Sort {
    pub fn name(&self) -> &'static str {
        match self {
            Sort::Type => "Type",
            Sort::IUniv => "IUniv",
            Sort::SSet => "SSet",
        }
    }
}

fn sort_value(s: Sort) -> Rc<V> {
    match s {
        Sort::Type => Rc::new(V::Type),
        Sort::IUniv => Rc::new(V::IUniv),
        Sort::SSet => Rc::new(V::SSet),
    }
}

fn pi_sort(dom: Sort, cod: Sort) -> Sort {
    if cod == Sort::Type && dom != Sort::SSet {
        Sort::Type
    } else {
        Sort::SSet
    }
}

fn sigma_sort(a: Sort, b: Sort) -> Sort {
    if a == Sort::Type && b == Sort::Type {
        Sort::Type
    } else {
        Sort::SSet
    }
}

pub struct Kernel<'g> {
    g: &'g Globals,
    goals: RefCell<Vec<(String, Rc<V>)>>,
    /// From stage 3: disables side conditions inside rule RHSs.
    trusted: bool,
    raw: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Display,
    Compare,
    Roundtrip,
}

type Scope = Vec<(String, String)>;

impl<'g> Kernel<'g> {
    pub fn new(g: &'g Globals) -> Kernel<'g> {
        Kernel { g, goals: RefCell::new(Vec::new()), trusted: false, raw: false }
    }

    pub fn new_raw(g: &'g Globals) -> Kernel<'g> {
        Kernel { g, goals: RefCell::new(Vec::new()), trusted: false, raw: true }
    }

    pub fn mentions(&self, v: &V, name: &str) -> bool {
        occurs(name, &self.quote_roundtrip(v))
    }

    pub fn subst_rigid(&self, v: &Rc<V>, name: &str, x: &Rc<V>) -> Rc<V> {
        self.subst_go(v, name, x, &mut HashMap::new())
    }

    fn subst_env(
        &self,
        env: &Env,
        name: &str,
        x: &Rc<V>,
        body: &Term,
        memo: &mut HashMap<*const V, Rc<V>>,
    ) -> Option<Env> {
        let mut changed = occurs(name, body);
        let mut bindings: Vec<(String, Rc<V>)> = Vec::with_capacity(env.0.len() + 1);
        for (n, w) in &env.0 {
            let w2 = self.subst_go(w, name, x, memo);
            changed |= !Rc::ptr_eq(w, &w2);
            bindings.push((n.clone(), w2));
        }
        if !changed {
            return None;
        }
        bindings.push((name.to_string(), x.clone()));
        Some(Env(bindings))
    }

    fn subst_go(
        &self,
        v: &Rc<V>,
        name: &str,
        x: &Rc<V>,
        memo: &mut HashMap<*const V, Rc<V>>,
    ) -> Rc<V> {
        let key = Rc::as_ptr(v);
        if let Some(w) = memo.get(&key) {
            return w.clone();
        }
        let same = |a: &Rc<V>, b: &Rc<V>| Rc::ptr_eq(a, b);
        let out = match &**v {
            V::Type | V::IUniv | V::SSet => v.clone(),
            V::Pi { binder, dom, cod, env } | V::Sigma { binder, dom, cod, env } => {
                let dom2 = self.subst_go(dom, name, x, memo);
                let env2 = self.subst_env(env, name, x, cod, memo);
                if same(dom, &dom2) && env2.is_none() {
                    v.clone()
                } else {
                    let env2 = env2.unwrap_or_else(|| env.clone());
                    if matches!(&**v, V::Pi { .. }) {
                        Rc::new(V::Pi { binder: binder.clone(), dom: dom2, cod: cod.clone(), env: env2 })
                    } else {
                        Rc::new(V::Sigma { binder: binder.clone(), dom: dom2, cod: cod.clone(), env: env2 })
                    }
                }
            }
            V::Lam { binder, body, env } => match self.subst_env(env, name, x, body, memo) {
                None => v.clone(),
                Some(env2) => Rc::new(V::Lam { binder: binder.clone(), body: body.clone(), env: env2 }),
            },
            V::PathP { line, left, right } => {
                let (l2, a2, b2) = (
                    self.subst_go(line, name, x, memo),
                    self.subst_go(left, name, x, memo),
                    self.subst_go(right, name, x, memo),
                );
                if same(line, &l2) && same(left, &a2) && same(right, &b2) {
                    v.clone()
                } else {
                    Rc::new(V::PathP { line: l2, left: a2, right: b2 })
                }
            }
            V::Pair(a, b) => {
                let (a2, b2) = (self.subst_go(a, name, x, memo), self.subst_go(b, name, x, memo));
                if same(a, &a2) && same(b, &b2) {
                    v.clone()
                } else {
                    Rc::new(V::Pair(a2, b2))
                }
            }
            V::Sys(bs) => {
                let bs2: Vec<(Rc<V>, Rc<V>)> = bs
                    .iter()
                    .map(|(f, w)| (self.subst_go(f, name, x, memo), self.subst_go(w, name, x, memo)))
                    .collect();
                if bs.iter().zip(&bs2).all(|((f, w), (f2, w2))| same(f, f2) && same(w, w2)) {
                    v.clone()
                } else {
                    self.sys(bs2)
                }
            }
            V::Formula(f) => {
                let mut changed = false;
                let mut acc = Formula::zero();
                for cl in &f.clauses {
                    let mut conj = Formula::one();
                    for l in cl {
                        let a = self.subst_go(&l.atom, name, x, memo);
                        if same(&l.atom, &a) {
                            conj = conj.min(&Formula { clauses: vec![vec![l.clone()]] });
                            continue;
                        }
                        changed = true;
                        let fa = self.face_formula(&a).unwrap_or_else(Formula::zero);
                        conj = conj.min(&if l.neg { fa.neg() } else { fa });
                    }
                    acc = acc.max(&conj);
                }
                if changed {
                    Rc::new(V::Formula(acc))
                } else {
                    v.clone()
                }
            }
            V::Neutral { head, spine } => {
                let mut changed = head == name;
                let elims: Vec<Elim> = spine
                    .iter()
                    .map(|e| match e {
                        Elim::App(a) => {
                            let a2 = self.subst_go(a, name, x, memo);
                            changed |= !same(a, &a2);
                            Elim::App(a2)
                        }
                        Elim::PApp { arg, left, right } => {
                            let (g2, l2, r2) = (
                                self.subst_go(arg, name, x, memo),
                                self.subst_go(left, name, x, memo),
                                self.subst_go(right, name, x, memo),
                            );
                            changed |= !(same(arg, &g2) && same(left, &l2) && same(right, &r2));
                            Elim::PApp { arg: g2, left: l2, right: r2 }
                        }
                    })
                    .collect();
                if !changed {
                    v.clone()
                } else {
                    let mut w = if head == name {
                        x.clone()
                    } else {
                        Rc::new(V::Neutral { head: head.clone(), spine: Vec::new() })
                    };
                    for e in &elims {
                        w = self.apply_elim(w, e);
                    }
                    w
                }
            }
        };
        memo.insert(key, out.clone());
        out
    }

    fn is_form(&self, c: &Ctx, forms: &[&str], x: &str) -> bool {
        !self.raw && forms.contains(&x) && !c.locals.iter().any(|l| l.surface == *x)
    }

    pub fn take_goals(&self) -> Vec<(String, Rc<V>)> {
        self.goals.borrow().clone()
    }

    pub fn fresh(&self, hint: &str) -> String {
        self.g.fresh(hint)
    }

    pub fn rigid_value(&self, u: &str) -> Rc<V> {
        Rc::new(V::Neutral { head: u.to_string(), spine: Vec::new() })
    }

    fn fail(&self, c: &Ctx, msg: String) -> String {
        if c.locals.is_empty() {
            return msg;
        }
        let mut s = msg;
        s.push_str("\n    context:");
        for l in &c.locals {
            s.push_str(&format!("\n        {} : {}", l.surface, self.disp(&l.ty)));
        }
        s
    }

    fn i_val(&self) -> Rc<V> {
        Rc::new(V::Neutral { head: "I".to_string(), spine: Vec::new() })
    }

    // ---- evaluation ----------------------------------------------------

    pub fn eval(&self, env: &Env, t: &Term) -> Rc<V> {
        match t {
            Term::Type => Rc::new(V::Type),

            Term::Var(x) => {
                if let Some(v) = env.lookup(x) {
                    v
                } else if let Some(g) = self.g.get(x) {
                    if let Some(b) = g.builtin {
                        if b.arity == 0 {
                            if let Some(f) = b.reduce {
                                if let Some(v) = f(self, &[]) {
                                    return v;
                                }
                            }
                        }
                    }
                    match &g.value {
                        Some(v) => v.clone(),
                        None => Rc::new(V::Neutral { head: x.clone(), spine: Vec::new() }),
                    }
                } else {
                    Rc::new(V::Neutral { head: x.clone(), spine: Vec::new() })
                }
            }

            // Holes evaluate like variables: this lets quoted hole values
            // (e.g. path endpoints recorded in a rule's right-hand side)
            // resolve to the values bound by matching. Unbound holes stay
            // neutral with a `?`-marked head.
            Term::Hole(x) => {
                if let Some(v) = env.lookup(x) {
                    v
                } else if let Some(g) = self.g.get(x) {
                    if let Some(b) = g.builtin {
                        if b.arity == 0 {
                            if let Some(f) = b.reduce {
                                if let Some(v) = f(self, &[]) {
                                    return v;
                                }
                            }
                        }
                    }
                    match &g.value {
                        Some(v) => v.clone(),
                        None => Rc::new(V::Neutral { head: format!("?{}", x), spine: Vec::new() }),
                    }
                } else {
                    Rc::new(V::Neutral { head: format!("?{}", x), spine: Vec::new() })
                }
            }

            Term::App(f, a) => {
                let fv = self.eval(env, f);
                let av = self.eval(env, a);
                self.apply(fv, av)
            }

            Term::PApp { path, arg, left, right } => {
                let pv = self.eval(env, path);
                let av = self.eval(env, arg);
                self.apply_path(pv, av, env, left, right)
            }

            Term::Lambda { binder, body, .. } => Rc::new(V::Lam {
                binder: binder.clone(),
                body: Rc::new((**body).clone()),
                env: env.clone(),
            }),

            Term::Endpoint(b) => Rc::new(V::Formula(if *b { Formula::one() } else { Formula::zero() })),

            Term::FaceAnd(a, b) | Term::FaceOr(a, b) => {
                let fa = self.face_formula(&self.eval(env, a)).unwrap_or_else(Formula::zero);
                let fb = self.face_formula(&self.eval(env, b)).unwrap_or_else(Formula::zero);
                Rc::new(V::Formula(if matches!(t, Term::FaceAnd(..)) { fa.min(&fb) } else { fa.max(&fb) }))
            }

            Term::Sys(bs) => {
                let faces: Vec<Rc<V>> = bs.iter().map(|(f, _)| self.eval(env, f)).collect();
                if let Some(k) = faces
                    .iter()
                    .position(|f| self.face_formula(f).is_some_and(|ff| ff.is_one()))
                {
                    return self.eval(env, &bs[k].1);
                }
                let branches = faces
                    .into_iter()
                    .zip(bs)
                    .filter(|(f, _)| !self.face_formula(f).is_some_and(|ff| ff.is_zero()))
                    .map(|(f, (_, t))| (f, self.eval(env, t)))
                    .collect();
                self.sys(branches)
            }

            Term::Let { binder, annot: _, value, body } => {
                let vv = self.eval(env, value);
                self.eval(&env.extend(binder, vv), body)
            }

            Term::Arrow(a, b) => Rc::new(V::Pi {
                binder: "_".to_owned(),
                dom: self.eval(env, a),
                cod: Rc::new((**b).clone()),
                env: env.clone(),
            }),

            Term::Forall { binder, annot, body } => Rc::new(V::Pi {
                binder: binder.clone(),
                dom: match annot {
                    Some(a) => self.eval(env, a),
                    None => Rc::new(V::Neutral {
                        head: "?missing-domain".to_owned(),
                        spine: Vec::new(),
                    }),
                },
                cod: Rc::new((**body).clone()),
                env: env.clone(),
            }),

            Term::Exists { binder, annot, body } => Rc::new(V::Sigma {
                binder: binder.clone(),
                dom: match annot {
                    Some(a) => self.eval(env, a),
                    None => Rc::new(V::Neutral {
                        head: "?missing-domain".to_owned(),
                        spine: Vec::new(),
                    }),
                },
                cod: Rc::new((**body).clone()),
                env: env.clone(),
            }),

            Term::Eq(a, b) => Rc::new(V::PathP {
                line: Rc::new(V::Neutral { head: "?line".to_owned(), spine: Vec::new() }),
                left: self.eval(env, a),
                right: self.eval(env, b),
            }),

            Term::Ascribe(t, _) => self.eval(env, t),

            Term::Pair { fst, fst_annot: _, snd } => {
                Rc::new(V::Pair(self.eval(env, fst), self.eval(env, snd)))
            }
        }
    }

    pub fn sys(&self, branches: Vec<(Rc<V>, Rc<V>)>) -> Rc<V> {
        let mut out: Vec<(Rc<V>, Rc<V>)> = Vec::new();
        for (f, v) in branches {
            let Some(ff) = self.face_formula(&f) else {
                out.push((f, v));
                continue;
            };
            let ff = Formula::from_clauses(ff.satisfiable_clauses());
            if ff.is_zero() {
                continue;
            }
            if ff.is_one() {
                return v;
            }
            match &*v {
                V::Sys(inner) => {
                    for (g, w) in inner {
                        let m = match self.face_formula(g) {
                            Some(gf) => ff.min(&gf),
                            None => ff.clone(),
                        };
                        let m = Formula::from_clauses(m.satisfiable_clauses());
                        if !m.is_zero() {
                            out.push((Rc::new(V::Formula(m)), w.clone()));
                        }
                    }
                }
                _ => out.push((Rc::new(V::Formula(ff)), v)),
            }
        }
        if out.len() == 1 {
            return out.pop().unwrap().1;
        }
        Rc::new(V::Sys(out))
    }

    fn sys_total(&self, bs: &[(Rc<V>, Rc<V>)]) -> Formula {
        let mut total = Formula::zero();
        for (f, _) in bs {
            if let Some(ff) = self.face_formula(f) {
                total = total.max(&ff);
            }
        }
        total
    }

    pub fn apply(&self, f: Rc<V>, a: Rc<V>) -> Rc<V> {
        match &*f {
            V::Lam { binder, body, env } => match &**body {
                Term::Var(x) if x == crate::kan::ABS => match env.lookup(x) {
                    Some(b) => self.subst_rigid(&b, binder, &a),
                    None => self.eval(&env.extend(binder, a), body),
                },
                _ => self.eval(&env.extend(binder, a), body),
            },

            V::Sys(bs) => self.sys(
                bs.iter().map(|(p, v)| (p.clone(), self.apply(v.clone(), a.clone()))).collect(),
            ),

            V::Neutral { head, spine } => {
                let mut spine = spine.clone();
                spine.push(Elim::App(a));
                self.stuck(head.clone(), spine)
            }

            _ => f,
        }
    }

    fn apply_path(&self, pv: Rc<V>, av: Rc<V>, env: &Env, left: &Term, right: &Term) -> Rc<V> {
        if matches!(&*pv, V::Lam { .. }) {
            return self.apply(pv, av);
        }
        if matches!(&*pv, V::Sys(_)) {
            return self.apply_path_value(pv, av, self.eval(env, left), self.eval(env, right));
        }
        if let V::Formula(f) = &*av {
            if f.is_zero() {
                return self.eval(env, left);
            }
            if f.is_one() {
                return self.eval(env, right);
            }
        }
        match &*pv {
            V::Neutral { head, spine } => {
                let mut spine = spine.clone();
                spine.push(Elim::PApp {
                    arg: av,
                    left: self.eval(env, left),
                    right: self.eval(env, right),
                });
                self.stuck(head.clone(), spine)
            }
            _ => pv,
        }
    }

    pub fn apply_path_value(&self, pv: Rc<V>, av: Rc<V>, left: Rc<V>, right: Rc<V>) -> Rc<V> {
        if matches!(&*pv, V::Lam { .. }) {
            return self.apply(pv, av);
        }
        if let V::Sys(bs) = &*pv {
            return self.sys(
                bs.iter()
                    .map(|(p, v)| {
                        (
                            p.clone(),
                            self.apply_path_value(
                                v.clone(),
                                av.clone(),
                                left.clone(),
                                right.clone(),
                            ),
                        )
                    })
                    .collect(),
            );
        }
        if let V::Formula(f) = &*av {
            if f.is_zero() {
                return left;
            }
            if f.is_one() {
                return right;
            }
        }
        match &*pv {
            V::Neutral { head, spine } => {
                let mut spine = spine.clone();
                spine.push(Elim::PApp { arg: av, left, right });
                self.stuck(head.clone(), spine)
            }
            _ => pv,
        }
    }

    fn apply_elim(&self, v: Rc<V>, e: &Elim) -> Rc<V> {
        match e {
            Elim::App(a) => self.apply(v, a.clone()),
            Elim::PApp { arg, left, right } => {
                self.apply_path_value(v, arg.clone(), left.clone(), right.clone())
            }
        }
    }

    fn stuck(&self, head: String, spine: Vec<Elim>) -> Rc<V> {
        if let Some(g) = self.g.get(&head) {
            if let Some(b) = g.builtin {
                if let Some(red) = b.reduce {
                    if spine.len() == b.arity && spine.iter().all(|e| matches!(e, Elim::App(_))) {
                        let args: Vec<Rc<V>> = spine
                            .iter()
                            .map(|e| match e {
                                Elim::App(a) => a.clone(),
                                Elim::PApp { .. } => unreachable!(),
                            })
                            .collect();
                        if let Some(v) = red(self, &args) {
                            return v;
                        }
                    }
                }
            }
            for rule in &g.rules {
                if rule.patterns.len() <= spine.len() {
                    let mut binds = Vec::new();
                    if rule
                        .patterns
                        .iter()
                        .zip(&spine)
                        .all(|(p, e)| self.match_elim(p, e, &mut binds, &[]))
                    {
                        let mut res = self.eval(&Env::from_binds(binds), &rule.rhs);
                        for extra in &spine[rule.patterns.len()..] {
                            res = self.apply_elim(res, extra);
                        }
                        return res;
                    }
                }
            }
        }
        Rc::new(V::Neutral { head, spine })
    }

    // ---- rule matching ---------------------------------------------------

    fn match_elim(
        &self,
        p: &Term,
        e: &Elim,
        binds: &mut Vec<(String, Rc<V>)>,
        lam: &[(String, Rc<V>)],
    ) -> bool {
        match e {
            Elim::App(v) => self.match_pat(p, v, binds, lam),
            Elim::PApp { .. } => false,
        }
    }

    fn match_pat(
        &self,
        pat: &Term,
        val: &Rc<V>,
        binds: &mut Vec<(String, Rc<V>)>,
        lam: &[(String, Rc<V>)],
    ) -> bool {
        if self.match_pat_struct(pat, val, binds, lam) {
            return true;
        }
        // A closed constant pattern (e.g. `0`, `Type`, or a global with a
        // value) can also match by evaluating it and comparing.
        if !has_hole(pat) {
            let v = self.eval(&Env::default(), &holes_to_vars(pat));
            if self.apart(&v, val) {
                return false;
            }
            return self.conv(&v, val);
        }
        false
    }

    fn rigid_head(&self, v: &V) -> Option<String> {
        match v {
            V::Type => Some("Type".to_string()),
            V::IUniv => Some("IUniv".to_string()),
            V::SSet => Some("SSet".to_string()),
            V::Pi { .. } => Some("#Pi".to_string()),
            V::Sigma { .. } => Some("#Sigma".to_string()),
            V::PathP { .. } => Some("#PathP".to_string()),
            V::Sys(_) => Some("#system".to_string()),
            V::Neutral { head, spine } => {
                if head == "glue" || head.starts_with('?') {
                    return None;
                }
                match self.g.get(head).and_then(|g| g.builtin) {
                    Some(b) if spine.len() < b.arity => None,
                    _ => Some(head.clone()),
                }
            }
            _ => None,
        }
    }

    fn apart(&self, a: &Rc<V>, b: &Rc<V>) -> bool {
        if let (V::Lam { binder, .. }, V::Lam { .. }) = (&**a, &**b) {
            let r = self.rigid_value(&self.fresh(binder));
            return self.apart(&self.apply(a.clone(), r.clone()), &self.apply(b.clone(), r));
        }
        match (self.rigid_head(a), self.rigid_head(b)) {
            (Some(x), Some(y)) => x != y && x != "#system" && y != "#system" || (x == "#system") != (y == "#system"),
            _ => false,
        }
    }

    fn match_pat_struct(
        &self,
        pat: &Term,
        val: &Rc<V>,
        binds: &mut Vec<(String, Rc<V>)>,
        lam: &[(String, Rc<V>)],
    ) -> bool {
        match pat {
            Term::Hole(n) => {
                if !lam.is_empty() {
                    let t = self.quote_roundtrip(val);
                    if lam.iter().any(|(name, _)| occurs(name, &t)) {
                        return false;
                    }
                }
                self.bind_hole(n, val, binds)
            }

            Term::Var(x) => {
                // A bound pattern variable matches exactly the rigid the
                // enclosing lambda pattern introduced.
                if lam.iter().any(|(m, _)| m == x) {
                    return matches!(
                        &**val,
                        V::Neutral { head, spine } if *head == *x && spine.is_empty()
                    );
                }
                match &**val {
                    V::Neutral { head, spine } => head == x && spine.is_empty(),
                    _ => false,
                }
            }

            Term::Endpoint(b) => matches!(&**val, V::Formula(f)
                if if *b { f.is_one() } else { f.is_zero() }),

            Term::Type => matches!(&**val, V::Type),

            Term::Ascribe(t, _) => self.match_pat_struct(t, val, binds, lam),

            // A lambda pattern matches any value by applying it to a rigid
            // named after the pattern's own binder (its unique name from
            // checking), and matching the body against the result, with the
            // binder standing for that rigid.
            Term::Lambda { binder, annot: None, body } => {
                let r = self.rigid_value(binder);
                let w = self.apply(val.clone(), r.clone());
                let mut lam2 = lam.to_vec();
                lam2.push((binder.clone(), r));
                self.match_pat_struct(body, &w, binds, &lam2)
            }

            Term::App(..) | Term::PApp { .. } => {
                let (head, args) = flatten_pat(pat);
                match head {
                    Term::Hole(n) => {
                        if args.is_empty() {
                            return self.bind_hole(n, val, binds);
                        }
                        // A higher-order (Miller) hole: `?F x1 … xn` with the
                        // `xk` distinct variables bound by enclosing lambda
                        // patterns. It matches any value, binding
                        // `F := \x1 … xn. val`.
                        let mut rigids: Vec<(String, Rc<V>)> = Vec::new();
                        for (is_papp, a) in args {
                            if is_papp {
                                return false;
                            }
                            let Term::Var(x) = a else { return false };
                            let Some((_, r)) = lam.iter().rev().find(|(m, _)| m == x) else {
                                return false;
                            };
                            if rigids.iter().any(|(m, _)| m == x) {
                                return false;
                            }
                            rigids.push((x.clone(), r.clone()));
                        }
                        self.bind_miller(n, &rigids, val, binds)
                    }
                    // An elaborated `a = b` pattern is the spine
                    // `PathP line left right`; match its endpoints.
                    Term::Var(h) if h == "PathP" && args.len() == 3 => match &**val {
                        V::PathP { left, right, .. } => {
                            self.match_pat_struct(args[1].1, left, binds, lam)
                                && self.match_pat_struct(args[2].1, right, binds, lam)
                        }
                        _ => false,
                    },
                    Term::Var(h) => match &**val {
                        V::Neutral { head: vh, spine } if h == vh => {
                            args.len() == spine.len()
                                && args
                                    .iter()
                                    .zip(spine)
                                    .all(|((is_papp, p), e)| match (is_papp, e) {
                                        (true, Elim::PApp { arg, .. }) => {
                                            self.match_pat_struct(p, arg, binds, lam)
                                        }
                                        (false, Elim::App(v)) => {
                                            self.match_pat_struct(p, v, binds, lam)
                                        }
                                        _ => false,
                                    })
                        }
                        _ => false,
                    },
                    _ => false,
                }
            }

            Term::Eq(a, b) => match &**val {
                V::PathP { left, right, .. } => {
                    self.match_pat_struct(a, left, binds, lam)
                        && self.match_pat_struct(b, right, binds, lam)
                }
                _ => false,
            },

            Term::Pair { fst, snd, .. } => match &**val {
                V::Pair(x, y) => {
                    self.match_pat_struct(fst, x, binds, lam)
                        && self.match_pat_struct(snd, y, binds, lam)
                }
                _ => false,
            },

            _ => false,
        }
    }

    fn bind_miller(
        &self,
        n: &str,
        rigids: &[(String, Rc<V>)],
        val: &Rc<V>,
        binds: &mut Vec<(String, Rc<V>)>,
    ) -> bool {
        let mut t = self.quote_roundtrip(val);
        for (name, _) in rigids.iter().rev() {
            t = Term::Lambda { binder: name.clone(), annot: None, body: Box::new(t) };
        }
        let v = self.eval(&Env::default(), &t);
        self.bind_hole(n, &v, binds)
    }

    fn bind_hole(&self, n: &str, val: &Rc<V>, binds: &mut Vec<(String, Rc<V>)>) -> bool {
        if let Some((_, bound)) = binds.iter().rev().find(|(m, _)| m == n) {
            return self.conv(bound, val);
        }
        binds.push((n.to_owned(), val.clone()));
        true
    }

    // ---- quoting / conversion --------------------------------------------

    fn quote(&self, v: &V, scope: &mut Scope, mode: Mode) -> Term {
        let display = mode == Mode::Display;
        match v {
            V::Type => Term::Type,

            V::IUniv => Term::Var("IUniv".to_string()),

            V::SSet => Term::Var("SSet".to_string()),

            V::Pi { binder, dom, cod, env } => {
                let dom_t = self.quote(dom, scope, mode);
                let name = self.binder_name(scope, binder, mode);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), spine: Vec::new() });
                let cod_t = self.quote(&self.eval(&env.extend(binder, rigid), cod), scope, mode);
                scope.pop();
                if occurs(&name, &cod_t) {
                    Term::Forall {
                        binder: name,
                        annot: Some(Box::new(dom_t)),
                        body: Box::new(cod_t),
                    }
                } else {
                    Term::Arrow(Box::new(dom_t), Box::new(cod_t))
                }
            }

            V::Sigma { binder, dom, cod, env } => {
                let dom_t = self.quote(dom, scope, mode);
                let name = self.binder_name(scope, binder, mode);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), spine: Vec::new() });
                let cod_t = self.quote(&self.eval(&env.extend(binder, rigid), cod), scope, mode);
                scope.pop();
                Term::Exists {
                    binder: name,
                    annot: Some(Box::new(dom_t)),
                    body: Box::new(cod_t),
                }
            }

            V::PathP { line, left, right } => {
                let left_t = self.quote(left, scope, mode);
                let right_t = self.quote(right, scope, mode);
                if display {
                    if let V::Lam { binder, body, env, .. } = &**line {
                        let name = self.binder_name(scope, binder, mode);
                        scope.push((binder.clone(), name.clone()));
                        let rigid =
                            Rc::new(V::Neutral { head: binder.clone(), spine: Vec::new() });
                        let body_t =
                            self.quote(&self.eval(&env.extend(binder, rigid), body), scope, mode);
                        scope.pop();
                        if !occurs(&name, &body_t) {
                            return Term::Eq(Box::new(left_t), Box::new(right_t));
                        }
                    }
                }
                let spine = Term::App(
                    Box::new(Term::App(
                        Box::new(Term::Var("PathP".to_string())),
                        Box::new(self.quote(line, scope, mode)),
                    )),
                    Box::new(left_t),
                );
                Term::App(Box::new(spine), Box::new(right_t))
            }

            V::Formula(f) => {
                if f.is_zero() {
                    return Term::Endpoint(false);
                }
                if f.is_one() {
                    return Term::Endpoint(true);
                }
                let mut clauses_t = Vec::new();
                for clause in &f.clauses {
                    let mut it = clause.iter();
                    let first = it.next().unwrap();
                    let mut t = self.quote_lit(first, scope, mode);
                    for l in it {
                        t = Term::App(
                            Box::new(Term::App(
                                Box::new(Term::Var("min".to_string())),
                                Box::new(t),
                            )),
                            Box::new(self.quote_lit(l, scope, mode)),
                        );
                    }
                    clauses_t.push(t);
                }
                let mut it = clauses_t.into_iter();
                let mut t = it.next().unwrap();
                for ct in it {
                    t = Term::App(
                        Box::new(Term::App(
                            Box::new(Term::Var("max".to_string())),
                            Box::new(t),
                        )),
                        Box::new(ct),
                    );
                }
                t
            }

            V::Sys(bs) if mode == Mode::Compare => {
                let me = Rc::new(V::Sys(bs.clone()));
                let mut t = Term::Var("#system".to_string());
                for cl in self.sys_total(bs).satisfiable_clauses() {
                    let r = self.restrict(&me, &cl);
                    let part = match &*r {
                        V::Sys(rbs) => self.quote_sys(rbs, scope, mode),
                        _ => self.quote(&r, scope, mode),
                    };
                    t = Term::App(Box::new(t), Box::new(part));
                }
                t
            }

            V::Sys(bs) => self.quote_sys(bs, scope, mode),

            V::Lam { binder, body, env } => {
                let name = self.binder_name(scope, binder, mode);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), spine: Vec::new() });
                let body_t = self.quote(&self.eval(&env.extend(binder, rigid), body), scope, mode);
                scope.pop();
                if !display {
                    if let Term::App(f, a) = &body_t {
                        if let Term::Var(x) = &**a {
                            if *x == name && !occurs(&name, f) {
                                return (**f).clone();
                            }
                        }
                    }
                    if let Term::PApp { path, arg, .. } = &body_t {
                        if let Term::Var(x) = &**arg {
                            if *x == name && !occurs(&name, path) {
                                return (**path).clone();
                            }
                        }
                    }
                }
                Term::Lambda { binder: name, annot: None, body: Box::new(body_t) }
            }

            V::Pair(a, b) => {
                let at = self.quote(a, scope, mode);
                let bt = self.quote(b, scope, mode);
                if !display {
                    if let (Some(f), Some(s)) =
                        (spine_args_of(&at, "first"), spine_args_of(&bt, "second"))
                    {
                        if f.len() == 3 && s.len() == 3
                            && f[0] == s[0] && f[1] == s[1] && f[2] == s[2]
                        {
                            return f[2].clone();
                        }
                    }
                }
                Term::Pair { fst: Box::new(at), fst_annot: None, snd: Box::new(bt) }
            }

            V::Neutral { head, .. }
                if display && crate::glue::display_arity(head).is_some_and(|n| {
                    crate::glue::spine_args(v, head, n).is_some()
                }) =>
            {
                let n = crate::glue::display_arity(head).unwrap();
                let args = crate::glue::spine_args(v, head, n).unwrap();
                let partial = |phi: &Rc<V>, x: &Rc<V>, scope: &mut Scope| match &**x {
                    V::Sys(bs) => self.quote_sys(bs, scope, mode),
                    _ if self.face_formula(phi).is_some_and(|f| f.is_zero()) => Term::Sys(Vec::new()),
                    _ => Term::Sys(vec![(self.quote_face(phi, scope, mode), self.quote(x, scope, mode))]),
                };
                match head.as_str() {
                    "Glue" => {
                        let sys = partial(&args[1], &args[2], scope);
                        app_terms("Glue", &[self.quote(&args[0], scope, mode), sys])
                    }
                    "glue" => {
                        let sys = partial(&args[1], &args[3], scope);
                        app_terms("glue", &[sys, self.quote(&args[4], scope, mode)])
                    }
                    _ => app_terms("unglue", &[self.quote(&args[3], scope, mode)]),
                }
            }

            V::Neutral { head, .. }
                if mode == Mode::Compare && head == "glue" && self.glue_eta(v, scope).is_some() =>
            {
                self.glue_eta(v, scope).unwrap()
            }

            V::Neutral { head, spine }
                if display
                    && head == "hcomp"
                    && spine.len() >= 4
                    && spine.iter().all(|e| matches!(e, Elim::App(_))) =>
            {
                let args: Vec<Rc<V>> = spine
                    .iter()
                    .map(|e| match e {
                        Elim::App(a) => a.clone(),
                        Elim::PApp { .. } => unreachable!(),
                    })
                    .collect();
                let hint = match &*args[2] {
                    V::Lam { binder, .. } => binder.clone(),
                    _ => "i".to_string(),
                };
                let r = self.fresh(&hint);
                let name = self.binder_name(scope, &hint, mode);
                let w = self.apply(args[2].clone(), self.rigid_value(&r));
                scope.push((r, name.clone()));
                let sys_t = match &*w {
                    V::Sys(bs) => self.quote_sys(bs, scope, mode),
                    _ => Term::Sys(vec![(
                        self.quote_face(&args[1], scope, mode),
                        self.quote(&w, scope, mode),
                    )]),
                };
                scope.pop();
                let mut t = Term::App(
                    Box::new(Term::App(
                        Box::new(Term::App(
                            Box::new(Term::Var("hcomp".to_string())),
                            Box::new(self.quote(&args[0], scope, mode)),
                        )),
                        Box::new(Term::Lambda { binder: name, annot: None, body: Box::new(sys_t) }),
                    )),
                    Box::new(self.quote(&args[3], scope, mode)),
                );
                for a in &args[4..] {
                    t = Term::App(Box::new(t), Box::new(self.quote(a, scope, mode)));
                }
                t
            }

            V::Neutral { head, spine } => {
                if !display {
                    if let Some(g) = self.g.get(head) {
                        if let Some(b) = g.builtin {
                            if b.reduce.is_some()
                                && spine.len() < b.arity
                                && spine.iter().all(|e| matches!(e, Elim::App(_)))
                            {
                                return self.quote_builtin_eta(head, spine, b, scope, mode);
                            }
                        }
                    }
                }
                let printed = match scope.iter().rev().find(|(o, _)| o == head) {
                    Some((_, p)) => p.clone(),
                    None => {
                        if display {
                            strip_unique(head).to_string()
                        } else {
                            head.clone()
                        }
                    }
                };
                let mut t = match head.strip_prefix('?') {
                    Some(h) => Term::Hole(if display {
                        strip_unique(h).to_string()
                    } else {
                        h.to_string()
                    }),
                    None => Term::Var(printed),
                };
                for e in spine {
                    t = match e {
                        Elim::App(a) => {
                            Term::App(Box::new(t), Box::new(self.quote(a, scope, mode)))
                        }
                        Elim::PApp { arg, left, right } => match mode {
                            Mode::Roundtrip => Term::PApp {
                                path: Box::new(t),
                                arg: Box::new(self.quote(arg, scope, mode)),
                                left: Box::new(self.quote(left, scope, mode)),
                                right: Box::new(self.quote(right, scope, mode)),
                            },
                            _ => Term::App(Box::new(t), Box::new(self.quote(arg, scope, mode))),
                        },
                    };
                }
                t
            }
        }
    }

    fn glue_eta(&self, v: &V, scope: &mut Scope) -> Option<Term> {
        let args = crate::glue::spine_args(v, "glue", 5)?;
        let inner = crate::glue::spine_args(&args[4], "unglue", 4)?;
        let x = self.quote(&inner[3], scope, Mode::Compare);
        if self.quote(&args[3], scope, Mode::Compare) == x {
            Some(x)
        } else {
            None
        }
    }

    fn quote_sys(&self, bs: &[(Rc<V>, Rc<V>)], scope: &mut Scope, mode: Mode) -> Term {
        Term::Sys(
            bs.iter()
                .map(|(f, v)| (self.quote_face(f, scope, mode), self.quote(v, scope, mode)))
                .collect(),
        )
    }

    fn quote_face(&self, f: &Rc<V>, scope: &mut Scope, mode: Mode) -> Term {
        let Some(ff) = self.face_formula(f).filter(|_| mode == Mode::Display) else {
            return self.quote(f, scope, mode);
        };
        let ff = Formula::from_clauses(ff.satisfiable_clauses());
        if ff.is_zero() {
            return Term::Var("false".to_string());
        }
        if ff.is_one() {
            return Term::Var("true".to_string());
        }
        let mut clauses = ff.clauses.iter().rev().map(|cl| {
            let mut lits = cl.iter().rev().map(|l| {
                Term::Eq(
                    Box::new(self.quote(&l.atom, scope, mode)),
                    Box::new(Term::Endpoint(!l.neg)),
                )
            });
            let first = lits.next().unwrap();
            lits.fold(first, |acc, t| Term::FaceAnd(Box::new(t), Box::new(acc)))
        });
        let first = clauses.next().unwrap();
        clauses.fold(first, |acc, t| Term::FaceOr(Box::new(t), Box::new(acc)))
    }

    pub fn disp_face(&self, f: &Rc<V>) -> String {
        self.quote_face(f, &mut Vec::new(), Mode::Display).to_string()
    }

    fn quote_lit(&self, l: &crate::interval::Lit, scope: &mut Scope, mode: Mode) -> Term {
        let at = self.quote(&l.atom, scope, mode);
        if l.neg {
            Term::App(Box::new(Term::Var("neg".to_string())), Box::new(at))
        } else {
            at
        }
    }

    fn quote_builtin_eta(
        &self,
        head: &str,
        spine: &[Elim],
        b: &'static crate::builtins::Builtin,
        scope: &mut Scope,
        mode: Mode,
    ) -> Term {
        let missing = b.arity - spine.len();
        let roundtrip = mode == Mode::Roundtrip;
        let mut v = Rc::new(V::Neutral {
            head: head.to_string(),
            spine: spine.to_vec(),
        });
        let mut scope2 = scope.clone();
        let mut printed = Vec::new();
        for k in 0..missing {
            let h = self.fresh("#eta");
            let p = if roundtrip { self.fresh("x") } else { format!("#{}", scope.len() + k) };
            let r = Rc::new(V::Neutral { head: h.clone(), spine: Vec::new() });
            scope2.push((h, p.clone()));
            printed.push(p);
            v = self.apply(v, r);
        }
        let body = self.quote(&v, &mut scope2, mode);
        let mut cur = body;
        for p in printed.iter().rev() {
            cur = match try_eta(&cur, p) {
                Some(t) => t,
                None => Term::Lambda { binder: p.clone(), annot: None, body: Box::new(cur) },
            };
        }
        cur
    }

    fn binder_name(&self, scope: &Scope, binder: &str, mode: Mode) -> String {
        match mode {
            Mode::Roundtrip => self.fresh(binder),
            _ => binder_name(scope, binder, mode),
        }
    }

    pub fn conv(&self, a: &Rc<V>, b: &Rc<V>) -> bool {
        self.quote(a, &mut Vec::new(), Mode::Compare)
            == self.quote(b, &mut Vec::new(), Mode::Compare)
    }

    pub fn quote_roundtrip(&self, v: &V) -> Term {
        self.quote(v, &mut Vec::new(), Mode::Roundtrip)
    }

    pub fn quote_compare(&self, v: &V) -> Term {
        self.quote(v, &mut Vec::new(), Mode::Compare)
    }

    fn face_formula(&self, v: &Rc<V>) -> Option<Formula> {
        match &**v {
            V::Formula(f) => Some(f.clone()),
            V::Neutral { .. } => Some(Formula::atom(self, v.clone())),
            _ => None,
        }
    }

    fn face_conj(&self, c: &Ctx) -> Formula {
        let mut acc = Formula::one();
        for f in &c.faces {
            if let Some(fm) = self.face_formula(f) {
                acc = acc.min(&fm);
            }
        }
        acc
    }

    fn face_clauses(&self, c: &Ctx) -> Vec<Vec<Lit>> {
        self.face_conj(c).satisfiable_clauses()
    }

    fn restrict(&self, v: &Rc<V>, cl: &[Lit]) -> Rc<V> {
        let t = self.quote(v, &mut Vec::new(), Mode::Roundtrip);
        let mut env = Env::default();
        for (x, b) in clause_subst(cl) {
            let fv = if b { Formula::one() } else { Formula::zero() };
            env = env.extend(&x, Rc::new(V::Formula(fv)));
        }
        self.eval(&env, &t)
    }

    pub fn conv_ctx(&self, c: &Ctx, a: &Rc<V>, b: &Rc<V>) -> bool {
        self.face_clauses(c)
            .iter()
            .all(|cl| {
                let ra = self.restrict(a, cl);
                let rb = self.restrict(b, cl);
                self.conv(&ra, &rb)
            })
    }

    pub fn entails(&self, c: &Ctx, psi: &Rc<V>) -> bool {
        let Some(f) = self.face_formula(psi) else {
            return false;
        };
        self.face_clauses(c).iter().all(|cl| {
            let mut map = std::collections::HashMap::new();
            for lit in cl {
                map.insert(lit.key.clone(), !lit.neg);
            }
            f.assign(&map).is_one()
        })
    }

    pub fn key_of(&self, v: &V) -> String {
        self.quote(v, &mut Vec::new(), Mode::Compare).to_string()
    }

    pub fn disp(&self, v: &V) -> String {
        self.quote(v, &mut Vec::new(), Mode::Display).to_string()
    }

    pub fn nf(&self, v: &Rc<V>) -> String {
        self.disp(v)
    }

    // ---- bidirectional checking -------------------------------------------

    pub fn infer(&self, c: &Ctx, t: &Term) -> Result<(Term, Rc<V>), String> {
        match t {
            Term::Type => Ok((Term::Type, Rc::new(V::Type))),

            Term::Var(x) => {
                if let Some(l) = c.locals.iter().rev().find(|l| l.surface == *x) {
                    if let Some(phi) = &l.guard {
                        if !self.entails(c, phi) {
                            return Err(self.fail(c, format!(
                                "`{}` is only defined on the face `{}`, which does not hold here",
                                x,
                                self.disp_face(phi)
                            )));
                        }
                    }
                    Ok((Term::Var(l.unique.clone()), l.ty.clone()))
                } else if !self.raw && KAN_FORMS.contains(&x.as_str()) {
                    Err(self.fail(c, kan_form_error(x)))
                } else if !self.raw && GLUE_FORMS.contains(&x.as_str()) {
                    Err(self.fail(c, glue_form_error(x)))
                } else if let Some(g) = self.g.get(x) {
                    Ok((Term::Var(x.clone()), g.ty.clone()))
                } else {
                    Err(self.fail(c, format!("unknown variable `{}`", x)))
                }
            }

            Term::Hole(x) => Err(self.fail(c, format!(
                "cannot infer a type for hole `?{}`; holes are only allowed where a type is expected",
                x
            ))),

            Term::App(f, a) => {
                let (head, args) = flatten_spine(t);
                if let Term::Var(h) = head {
                    if self.is_form(c, GLUE_FORMS, h) {
                        return self.infer_glue_form(c, h, &args);
                    }
                    if self.is_form(c, KAN_FORMS, h) {
                        let n = kan_form_arity(h);
                        if args.len() < n {
                            return Err(self.fail(c, kan_form_error(h)));
                        }
                        let (mut term, mut ty) = self.infer_kan(c, h, &args[..n])?;
                        for extra in &args[n..] {
                            (term, ty) = self.infer_app(c, term, ty, extra)?;
                        }
                        return Ok((term, ty));
                    }
                }
                let (f_e, ft) = self.infer(c, f)?;
                self.infer_app(c, f_e, ft, a)
            }

            Term::PApp { path, arg, .. } => {
                let (p_e, pt) = self.infer(c, path)?;
                match &*pt {
                    V::PathP { line, left, right } => {
                        let a_e = self.check(c, arg, &self.i_val())?;
                        let av = self.eval(&c.env, &a_e);
                        let ty = self.apply(line.clone(), av);
                        let term = Term::PApp {
                            path: Box::new(p_e),
                            arg: Box::new(a_e),
                            left: Box::new(
                                self.quote(left, &mut Vec::new(), Mode::Roundtrip),
                            ),
                            right: Box::new(
                                self.quote(right, &mut Vec::new(), Mode::Roundtrip),
                            ),
                        };
                        Ok((term, ty))
                    }
                    other => Err(self.fail(c, format!(
                        "cannot apply a non-function of type `{}`",
                        self.disp(other)
                    ))),
                }
            }

            Term::Arrow(a, b) => {
                let (a_e, s1) = self.infer_type(c, a)?;
                let (b_e, s2) = self.infer_type(c, b)?;
                Ok((Term::Arrow(Box::new(a_e), Box::new(b_e)), sort_value(pi_sort(s1, s2))))
            }

            Term::Forall { binder, annot, body } => {
                let ann = annot.as_ref().ok_or_else(|| {
                    self.fail(c, format!("cannot infer `forall {}` without an annotation", binder))
                })?;
                let (ann_e, s1) = self.infer_type(c, ann)?;
                let dom = self.eval(&c.env, &ann_e);
                let u = self.fresh(binder);
                let c2 = c.rigid(binder, u.clone(), dom.clone());
                let (body_e, s2) = self.infer_type(&c2, body)?;
                Ok((
                    Term::Forall {
                        binder: u,
                        annot: Some(Box::new(ann_e)),
                        body: Box::new(body_e),
                    },
                    sort_value(pi_sort(s1, s2)),
                ))
            }

            Term::Exists { binder, annot, body } => {
                let ann = annot.as_ref().ok_or_else(|| {
                    self.fail(c, format!("cannot infer `exists {}` without an annotation", binder))
                })?;
                let (ann_e, s1) = self.infer_type(c, ann)?;
                let dom = self.eval(&c.env, &ann_e);
                let u = self.fresh(binder);
                let c2 = c.rigid(binder, u.clone(), dom.clone());
                let (body_e, s2) = self.infer_type(&c2, body)?;
                Ok((
                    Term::Exists {
                        binder: u,
                        annot: Some(Box::new(ann_e)),
                        body: Box::new(body_e),
                    },
                    sort_value(sigma_sort(s1, s2)),
                ))
            }

            Term::Eq(a, b) => {
                let (a_e, ta) = self.infer(c, a)?;
                let sa = self.sort_of(c, &ta).map_err(|e| self.fail(c, e))?;
                if sa != Sort::Type {
                    return Err(self.fail(c, format!(
                        "`=` needs a type in `Type`, but `{}` lives in `{}`",
                        self.disp(&ta),
                        sa.name()
                    )));
                }
                let b_e = self.check(c, b, &ta)?;
                let u = self.fresh("_");
                let line = Term::Lambda {
                    binder: u,
                    annot: None,
                    body: Box::new(self.quote(&ta, &mut Vec::new(), Mode::Roundtrip)),
                };
                let term = Term::App(
                    Box::new(Term::App(
                        Box::new(Term::App(
                            Box::new(Term::Var("PathP".to_string())),
                            Box::new(line),
                        )),
                        Box::new(a_e),
                    )),
                    Box::new(b_e),
                );
                Ok((term, Rc::new(V::Type)))
            }

            Term::Lambda { .. } => Err(self.fail(
                c,
                "cannot infer the type of a lambda; check it against a known type".to_string(),
            )),

            Term::Pair { .. } => Err(self.fail(
                c,
                "cannot infer the type of a pair; check it against an exists type".to_string(),
            )),

            Term::Sys(_) => Err(self.fail(
                c,
                "cannot infer the type of a system; check it against a known type".to_string(),
            )),

            Term::Endpoint(_) => Ok((t.clone(), self.i_val())),

            Term::FaceAnd(..) | Term::FaceOr(..) => Err(self.fail(
                c,
                format!("`{}` is a face; faces may only appear on the left of `|->`", t),
            )),

            Term::Let { binder, annot, value, body } => {
                let (u, ann_e, v_e, c2) = self.elab_let(c, binder, annot, value)?;
                let (b_e, ty) = self.infer(&c2, body)?;
                Ok((
                    Term::Let {
                        binder: u,
                        annot: ann_e.map(Box::new),
                        value: Box::new(v_e),
                        body: Box::new(b_e),
                    },
                    ty,
                ))
            }

            Term::Ascribe(t, ann) => {
                let (ann_e, _) = self.infer_type(c, ann)?;
                let tv = self.eval(&c.env, &ann_e);
                let t_e = self.check(c, t, &tv)?;
                Ok((Term::Ascribe(Box::new(t_e), Box::new(ann_e)), tv))
            }
        }
    }

    fn infer_app(
        &self,
        c: &Ctx,
        f_e: Term,
        ft: Rc<V>,
        a: &Term,
    ) -> Result<(Term, Rc<V>), String> {
        match &*ft {
            V::Pi { binder, dom, cod, env } => {
                let a_e = self.check(c, a, dom)?;
                let av = self.eval(&c.env, &a_e);
                let ty = self.eval(&env.extend(binder, av), cod);
                let term = Term::App(Box::new(f_e), Box::new(a_e));
                self.run_side_conditions(c, &term)?;
                Ok((term, ty))
            }
            V::PathP { line, left, right } => {
                let a_e = self.check(c, a, &self.i_val())?;
                let av = self.eval(&c.env, &a_e);
                let ty = self.apply(line.clone(), av);
                let term = Term::PApp {
                    path: Box::new(f_e),
                    arg: Box::new(a_e),
                    left: Box::new(self.quote(left, &mut Vec::new(), Mode::Roundtrip)),
                    right: Box::new(self.quote(right, &mut Vec::new(), Mode::Roundtrip)),
                };
                Ok((term, ty))
            }
            other => Err(self.fail(c, format!(
                "cannot apply a non-function of type `{}`",
                self.disp(other)
            ))),
        }
    }

    fn check_branches(
        &self,
        c: &Ctx,
        bs: &[(Term, Term)],
        ty: &Rc<V>,
    ) -> Result<(Vec<(Term, Term)>, Formula), String> {
        let mut out: Vec<(Term, Term)> = Vec::new();
        let mut faces: Vec<Rc<V>> = Vec::new();
        let mut total = Formula::zero();
        for (f, t) in bs {
            let f_e = self.check_face(c, f)?;
            let fv = self.eval(&c.env, &f_e);
            if let Some(ff) = self.face_formula(&fv) {
                total = total.max(&ff);
            }
            let t_e = self.check(&c.assume(fv.clone()), t, ty)?;
            out.push((f_e, t_e));
            faces.push(fv);
        }
        if !self.trusted {
            for k in 0..out.len() {
                for l in (k + 1)..out.len() {
                    let c2 = c.assume(faces[k].clone()).assume(faces[l].clone());
                    let vk = self.eval(&c.env, &out[k].1);
                    let vl = self.eval(&c.env, &out[l].1);
                    if !self.conv_ctx(&c2, &vk, &vl) {
                        let both = match (self.face_formula(&faces[k]), self.face_formula(&faces[l])) {
                            (Some(a), Some(b)) => Rc::new(V::Formula(a.min(&b))),
                            _ => faces[k].clone(),
                        };
                        return Err(self.fail(c, format!(
                            "system branches disagree on `{}`: `{}` vs `{}`",
                            self.disp_face(&both),
                            self.disp(&vk),
                            self.disp(&vl)
                        )));
                    }
                }
            }
        }
        Ok((out, total))
    }

    fn check_face(&self, c: &Ctx, f: &Term) -> Result<Term, String> {
        match f {
            Term::Var(x) if x == "true" => Ok(Term::Endpoint(true)),
            Term::Var(x) if x == "false" => Ok(Term::Endpoint(false)),
            Term::FaceAnd(a, b) => {
                Ok(app_terms("min", &[self.check_face(c, a)?, self.check_face(c, b)?]))
            }
            Term::FaceOr(a, b) => {
                Ok(app_terms("max", &[self.check_face(c, a)?, self.check_face(c, b)?]))
            }
            Term::Eq(r, e) => match &**e {
                Term::Endpoint(one) => {
                    let r_e = self.check(c, r, &self.i_val())?;
                    Ok(if *one { r_e } else { app_terms("neg", &[r_e]) })
                }
                _ => Err(self.fail(c, format!(
                    "face `{}` must have the form `r = 0` or `r = 1`",
                    f
                ))),
            },
            Term::Var(x) => match c.locals.iter().rev().find(|l| l.surface == *x) {
                Some(l) if l.face_var => Ok(Term::Var(l.unique.clone())),
                Some(l) if self.conv(&l.ty, &self.i_val()) => Err(self.fail(c, format!(
                    "`{}` is an interval, not a face; write `{} = 0` or `{} = 1`",
                    x, x, x
                ))),
                _ => Err(self.fail(c, not_a_face(f))),
            },
            _ => Err(self.fail(c, not_a_face(f))),
        }
    }

    fn check_kan_system(
        &self,
        c: &Ctx,
        name: &str,
        s: &Term,
        fam: &dyn Fn(&Rc<V>) -> Rc<V>,
    ) -> Result<(String, Vec<(Term, Term)>, Term, Rc<V>), String> {
        let (binder, annot, bs) = match s {
            Term::Lambda { binder, annot, body } => match &**body {
                Term::Sys(bs) => (binder, annot, bs),
                _ => return Err(self.fail(c, kan_form_error(name))),
            },
            _ => return Err(self.fail(c, kan_form_error(name))),
        };
        if let Some(ann) = annot {
            let (ann_e, _) = self.infer_type(c, ann)?;
            if !self.conv(&self.eval(&c.env, &ann_e), &self.i_val()) {
                return Err(self.fail(c, kan_form_error(name)));
            }
        }
        let u = self.fresh(binder);
        let c_i = c.rigid(binder, u.clone(), self.i_val());
        let ty_i = fam(&self.rigid_value(&u));
        let (branches, total) = self.check_branches(&c_i, bs, &ty_i)?;
        for (f_e, _) in &branches {
            if occurs(&u, f_e) {
                return Err(self.fail(c, format!(
                    "system face `{}` must not depend on `{}`",
                    self.disp_face(&self.eval(&c_i.env, f_e)),
                    binder
                )));
            }
        }
        let mut phi_t: Option<Term> = None;
        for (f_e, _) in &branches {
            phi_t = Some(match phi_t {
                None => f_e.clone(),
                Some(acc) => app_terms("max", &[acc, f_e.clone()]),
            });
        }
        let phi_t = phi_t.unwrap_or_else(|| Term::Endpoint(false));
        Ok((u, branches, phi_t, Rc::new(V::Formula(total))))
    }

    fn check_kan_base(
        &self,
        c: &Ctx,
        name: &str,
        system: &Term,
        phi: &Rc<V>,
        base: &Term,
    ) -> Result<(), String> {
        if self.trusted {
            return Ok(());
        }
        let sv = self.eval(&c.env, system);
        let s0 = self.apply(sv, Rc::new(V::Formula(Formula::zero())));
        let bv = self.eval(&c.env, base);
        if self.conv_ctx(&c.assume(phi.clone()), &s0, &bv) {
            Ok(())
        } else {
            Err(self.fail(c, format!(
                "`{}` base does not match the system on `{}`",
                name,
                self.disp_face(phi)
            )))
        }
    }

    fn infer_kan(&self, c: &Ctx, name: &str, args: &[&Term]) -> Result<(Term, Rc<V>), String> {
        match name {
            "hcomp" | "hfill" => {
                let a_e = self.check(c, args[0], &Rc::new(V::Type))?;
                let av = self.eval(&c.env, &a_e);
                let av2 = av.clone();
                let (u, branches, phi_t, phi) =
                    self.check_kan_system(c, name, args[1], &move |_| av2.clone())?;
                let a0_e = self.check(c, args[2], &av)?;
                let system = Term::Lambda {
                    binder: u.clone(),
                    annot: None,
                    body: Box::new(Term::Sys(branches.clone())),
                };
                self.check_kan_base(c, name, &system, &phi, &a0_e)?;
                if name == "hcomp" {
                    return Ok((app_terms("hcomp", &[a_e, phi_t, system, a0_e]), av));
                }
                let r_e = self.check(c, args[3], &self.i_val())?;
                let j = self.fresh("j");
                let r_min_j = app_terms("min", &[r_e.clone(), Term::Var(j.clone())]);
                let neg_r = app_terms("neg", &[r_e]);
                let mut filled: Vec<(Term, Term)> = branches
                    .iter()
                    .map(|(f, t)| (f.clone(), subst_term(t, &u, &r_min_j)))
                    .collect();
                filled.push((neg_r.clone(), a0_e.clone()));
                let psi = app_terms("max", &[phi_t, neg_r]);
                let fill_system = Term::Lambda {
                    binder: j,
                    annot: None,
                    body: Box::new(Term::Sys(filled)),
                };
                Ok((app_terms("hcomp", &[a_e, psi, fill_system, a0_e]), av))
            }
            "comp" => {
                let line_ty = Rc::new(V::Pi {
                    binder: "_".to_string(),
                    dom: self.i_val(),
                    cod: Rc::new(Term::Type),
                    env: Env::default(),
                });
                let l_e = self.check(c, args[0], &line_ty)?;
                let lv = self.eval(&c.env, &l_e);
                let lv2 = lv.clone();
                let (u, branches, phi_t, phi) =
                    self.check_kan_system(c, name, args[1], &move |i| self.apply(lv2.clone(), i.clone()))?;
                let a0_ty = self.apply(lv.clone(), Rc::new(V::Formula(Formula::zero())));
                let a0_e = self.check(c, args[2], &a0_ty)?;
                let system = Term::Lambda {
                    binder: u.clone(),
                    annot: None,
                    body: Box::new(Term::Sys(branches.clone())),
                };
                self.check_kan_base(c, name, &system, &phi, &a0_e)?;
                let moved: Vec<(Term, Term)> = branches
                    .into_iter()
                    .map(|(f, t)| {
                        let j = self.fresh("j");
                        let line = Term::Lambda {
                            binder: j.clone(),
                            annot: None,
                            body: Box::new(Term::App(
                                Box::new(l_e.clone()),
                                Box::new(app_terms("max", &[Term::Var(u.clone()), Term::Var(j)])),
                            )),
                        };
                        (f, app_terms("transp", &[line, Term::Var(u.clone()), t]))
                    })
                    .collect();
                let comp_system = Term::Lambda {
                    binder: u,
                    annot: None,
                    body: Box::new(Term::Sys(moved)),
                };
                let lid_ty = Term::App(Box::new(l_e.clone()), Box::new(Term::Endpoint(true)));
                let base = app_terms("transp", &[l_e, Term::Endpoint(false), a0_e]);
                let ty = self.apply(lv, Rc::new(V::Formula(Formula::one())));
                Ok((app_terms("hcomp", &[lid_ty, phi_t, comp_system, base]), ty))
            }
            _ => unreachable!(),
        }
    }

    fn infer_glue_form(&self, c: &Ctx, name: &str, args: &[&Term]) -> Result<(Term, Rc<V>), String> {
        let rt = |v: &Rc<V>| self.quote(v, &mut Vec::new(), Mode::Roundtrip);
        let (mut term, mut ty, used) = match name {
            "Glue" => {
                let bs = match args.get(1) {
                    Some(Term::Sys(bs)) => bs,
                    _ => return Err(self.fail(c, glue_form_error(name))),
                };
                let a_e = self.check(c, args[0], &Rc::new(V::Type))?;
                let av = self.eval(&c.env, &a_e);
                let sig = crate::glue::glue_sig(self, &av);
                let (branches, _) = self.check_branches(c, bs, &sig)?;
                let phi_t = branches
                    .iter()
                    .map(|(f, _)| f.clone())
                    .reduce(|acc, f| app_terms("max", &[acc, f]))
                    .unwrap_or(Term::Endpoint(false));
                (app_terms("Glue", &[a_e, phi_t, Term::Sys(branches)]), Rc::new(V::Type), 2)
            }
            "unglue" => {
                let Some(g) = args.first() else {
                    return Err(self.fail(c, glue_form_error(name)));
                };
                let (g_e, gty) = self.infer(c, g)?;
                let Some((a, phi, te)) = crate::glue::glue_args(&gty) else {
                    return Err(self.fail(c, format!(
                        "`unglue` expects an element of a `Glue` type, but `{}` has type `{}`",
                        g,
                        self.disp(&gty)
                    )));
                };
                (app_terms("unglue", &[rt(&a), rt(&phi), rt(&te), g_e]), a, 1)
            }
            _ => return Err(self.fail(c, glue_form_error(name))),
        };
        for extra in &args[used..] {
            (term, ty) = self.infer_app(c, term, ty, extra)?;
        }
        Ok((term, ty))
    }

    fn check_glue(&self, c: &Ctx, args: &[&Term], ty: &Rc<V>) -> Result<Term, String> {
        let Some((a, phi, te)) = crate::glue::glue_args(ty) else {
            return Err(self.fail(c, format!(
                "`glue` must be checked against a `Glue` type, not `{}`",
                self.disp(ty)
            )));
        };
        let sys = match args {
            [s @ Term::Sys(_), _] => *s,
            _ => {
                return Err(self.fail(
                    c,
                    "`glue` must be applied to a system `[phi |-> t, …]` and a base".to_string(),
                ))
            }
        };
        let t_ty = crate::glue::te_t(self, &a, &te);
        let t_e = self.check(&c.assume(phi.clone()), sys, &t_ty)?;
        let x_e = self.check(c, args[1], &a)?;
        if !self.trusted {
            let tv = self.eval(&c.env, &t_e);
            let xv = self.eval(&c.env, &x_e);
            crate::glue::side_glue(self, c, &a, &phi, &te, &tv, &xv).map_err(|e| self.fail(c, e))?;
        }
        let rt = |v: &Rc<V>| self.quote(v, &mut Vec::new(), Mode::Roundtrip);
        Ok(app_terms("glue", &[rt(&a), rt(&phi), rt(&te), t_e, x_e]))
    }

    pub fn check(&self, c: &Ctx, t: &Term, ty: &Rc<V>) -> Result<Term, String> {
        match t {
            Term::Lambda { binder, annot, body } => match &**ty {
                V::Pi { binder: pb, dom, cod, env } => {
                    if let Some(ann) = annot {
                        let (ann_e, _) = self.infer_type(c, ann)?;
                        let annv = self.eval(&c.env, &ann_e);
                        if !self.conv(&annv, dom) {
                            return Err(self.fail(c, format!(
                                "lambda annotation `{}` does not match expected domain `{}`",
                                self.disp(&annv),
                                self.disp(dom)
                            )));
                        }
                    }
                    let u = self.fresh(binder);
                    let codv = self.eval(&env.extend(pb, self.rigid_value(&u)), cod);
                    let c2 = c.rigid(binder, u.clone(), dom.clone());
                    let body_e = self.check(&c2, body, &codv)?;
                    Ok(Term::Lambda { binder: u, annot: None, body: Box::new(body_e) })
                }
                V::PathP { line, left, right } => {
                    if let Some(ann) = annot {
                        let (ann_e, _) = self.infer_type(c, ann)?;
                        let annv = self.eval(&c.env, &ann_e);
                        if !self.conv(&annv, &self.i_val()) {
                            return Err(self.fail(c, format!(
                                "lambda annotation `{}` does not match expected domain `I`",
                                self.disp(&annv)
                            )));
                        }
                    }
                    let u = self.fresh("i");
                    let r = Rc::new(V::Neutral { head: u.clone(), spine: Vec::new() });
                    let ty_body = self.apply(line.clone(), r.clone());
                    let c2 = c.bind_value(binder, u.clone(), self.i_val(), r);
                    let body_e = self.check(&c2, body, &ty_body)?;
                    let endpoints = [
                        (Formula::zero(), Rc::clone(left), "0"),
                        (Formula::one(), Rc::clone(right), "1"),
                    ];
                    for (e, endp, name) in endpoints {
                        let v = self.eval(
                            &c2.env.extend(&u, Rc::new(V::Formula(e))),
                            &body_e,
                        );
                        if !self.conv_ctx(&c2, &v, &endp) {
                            return Err(self.fail(c, format!(
                                "path endpoint mismatch at {}: expected `{}`, found `{}`",
                                name,
                                self.disp(&endp),
                                self.disp(&v)
                            )));
                        }
                    }
                    Ok(Term::Lambda { binder: u, annot: None, body: Box::new(body_e) })
                }
                other => Err(self.fail(
                    c,
                    format!("expected `{}`, but found a lambda", self.disp(other))
                )),
            },

            Term::Hole(n) => {
                self.goals.borrow_mut().push((n.clone(), ty.clone()));
                Ok(t.clone())
            }

            Term::Let { binder, annot, value, body } => {
                let (u, ann_e, v_e, c2) = self.elab_let(c, binder, annot, value)?;
                let b_e = self.check(&c2, body, ty)?;
                Ok(Term::Let {
                    binder: u,
                    annot: ann_e.map(Box::new),
                    value: Box::new(v_e),
                    body: Box::new(b_e),
                })
            }

            Term::Pair { fst, fst_annot, snd } => match &**ty {
                V::Sigma { binder, dom, cod, env } => {
                    if let Some(ann) = fst_annot {
                        let (ann_e, _) = self.infer_type(c, ann)?;
                        let annv = self.eval(&c.env, &ann_e);
                        if !self.conv_ctx(c, &annv, dom) {
                            return Err(self.fail(c, format!(
                                "pair annotation `{}` does not match expected domain `{}`",
                                self.disp(&annv),
                                self.disp(dom)
                            )));
                        }
                    }
                    let fst_e = self.check(c, fst, dom)?;
                    let fv = self.eval(&c.env, &fst_e);
                    let codv = self.eval(&env.extend(binder, fv), cod);
                    let snd_e = self.check(c, snd, &codv)?;
                    Ok(Term::Pair { fst: Box::new(fst_e), fst_annot: None, snd: Box::new(snd_e) })
                }
                other => Err(self.fail(
                    c,
                    format!("expected `{}`, but found a pair", self.disp(other))
                )),
            },

            Term::Ascribe(t2, ann) => {
                let (ann_e, _) = self.infer_type(c, ann)?;
                let tv = self.eval(&c.env, &ann_e);
                let t2_e = self.check(c, t2, &tv)?;
                if self.conv_ctx(c, &tv, ty) {
                    Ok(Term::Ascribe(Box::new(t2_e), Box::new(ann_e)))
                } else {
                    Err(self.fail(c, format!(
                        "ascription `{}` does not match expected type `{}`",
                        self.disp(&tv),
                        self.disp(ty)
                    )))
                }
            }

            Term::App(..)
                if matches!(flatten_spine(t).0, Term::Var(h) if h == "glue" && self.is_form(c, GLUE_FORMS, h)) =>
            {
                self.check_glue(c, &flatten_spine(t).1, ty)
            }

            Term::Sys(bs) => {
                let (branches, total) = self.check_branches(c, bs, ty)?;
                let total = Rc::new(V::Formula(total));
                if !self.entails(c, &total) {
                    return Err(self.fail(c, format!(
                        "system faces `{}` do not cover the context",
                        self.disp_face(&total)
                    )));
                }
                Ok(Term::Sys(branches))
            }

            _ => {
                let (t_e, it) = self.infer(c, t)?;
                if self.conv_ctx(c, &it, ty) {
                    Ok(t_e)
                } else {
                    Err(self.fail(c, format!(
                        "type mismatch: expected `{}`, but `{}` has type `{}`",
                        self.disp(ty),
                        t,
                        self.disp(&it)
                    )))
                }
            }
        }
    }

    pub fn infer_type(&self, c: &Ctx, t: &Term) -> Result<(Term, Sort), String> {
        let (t_e, tv) = self.infer(c, t)?;
        let s = self.sort_of(c, &tv).map_err(|e| self.fail(c, e))?;
        Ok((t_e, s))
    }

    fn sort_of(&self, c: &Ctx, v: &Rc<V>) -> Result<Sort, String> {
        match &**v {
            V::Type => Ok(Sort::Type),
            V::IUniv => Ok(Sort::IUniv),
            V::SSet => Ok(Sort::SSet),
            V::Pi { binder, dom, cod, env } => {
                let s1 = self.sort_of(c, dom)?;
                let u = self.fresh("#s");
                let r = Rc::new(V::Neutral { head: u, spine: Vec::new() });
                let codv = self.eval(&env.extend(binder, r), cod);
                let s2 = self.sort_of(c, &codv)?;
                Ok(pi_sort(s1, s2))
            }
            V::Sigma { binder, dom, cod, env } => {
                let s1 = self.sort_of(c, dom)?;
                let u = self.fresh("#s");
                let r = Rc::new(V::Neutral { head: u, spine: Vec::new() });
                let codv = self.eval(&env.extend(binder, r), cod);
                let s2 = self.sort_of(c, &codv)?;
                Ok(sigma_sort(s1, s2))
            }
            V::PathP { .. } => Ok(Sort::Type),
            V::Formula(_) | V::Lam { .. } | V::Pair(..) | V::Sys(_) => {
                Err(format!("`{}` is not a type", self.disp(v)))
            }
            V::Neutral { head, spine } => {
                let ty = self.type_of_neutral(c, head, spine)?;
                match &*ty {
                    V::Type => Ok(Sort::Type),
                    V::IUniv => Ok(Sort::IUniv),
                    V::SSet => Ok(Sort::SSet),
                    _ => Err(format!("`{}` is not a type", self.disp(v))),
                }
            }
        }
    }

    fn type_of_neutral(&self, c: &Ctx, head: &str, spine: &[Elim]) -> Result<Rc<V>, String> {
        let mut ty = if let Some(h) = head.strip_prefix('?') {
            return Err(format!("cannot compute the type of the hole `?{}`", h));
        } else if let Some(g) = self.g.get(head) {
            g.ty.clone()
        } else if let Some(l) = c.locals.iter().rev().find(|l| l.unique == head) {
            l.ty.clone()
        } else {
            return Err(format!("cannot compute the type of `{}`", head));
        };
        for e in spine {
            let next = match (e, &*ty) {
                (Elim::App(a), V::Pi { binder, cod, env, .. }) => {
                    self.eval(&env.extend(binder, a.clone()), cod)
                }
                (Elim::App(_), other) => {
                    return Err(format!(
                        "cannot compute the type of an over-applied `{}`",
                        self.disp(other)
                    ))
                }
                (Elim::PApp { arg, .. }, V::PathP { line, .. }) => {
                    self.apply(line.clone(), arg.clone())
                }
                (Elim::PApp { .. }, other) => {
                    return Err(format!(
                        "cannot compute the type of `{}` applied to an interval",
                        self.disp(other)
                    ))
                }
            };
            ty = next;
        }
        Ok(ty)
    }

    fn elab_let(
        &self,
        c: &Ctx,
        binder: &str,
        annot: &Option<Box<Term>>,
        value: &Term,
    ) -> Result<(String, Option<Term>, Term, Ctx), String> {
        match annot {
            Some(ann) => {
                let (ann_e, _) = self.infer_type(c, ann)?;
                let tv = self.eval(&c.env, &ann_e);
                let v_e = self.check(c, value, &tv)?;
                let vv = self.eval(&c.env, &v_e);
                let u = self.fresh(binder);
                Ok((u.clone(), Some(ann_e), v_e, c.bind_value(binder, u, tv, vv)))
            }
            None => {
                let (v_e, tv) = self.infer(c, value)?;
                let vv = self.eval(&c.env, &v_e);
                let u = self.fresh(binder);
                Ok((u.clone(), None, v_e, c.bind_value(binder, u, tv, vv)))
            }
        }
    }

    // ---- rule elaboration --------------------------------------------------

    fn check_pattern(
        &self,
        c: &Ctx,
        p: &Term,
        ty: &Rc<V>,
        lam: &[(String, String, Rc<V>)],
    ) -> Result<(Term, Ctx), String> {
        match p {
            Term::Hole(n) => {
                if let Some((_, u, _)) = lam.iter().rev().find(|(m, _, _)| m == n) {
                    return Ok((Term::Var(u.clone()), c.clone()));
                }
                if let Some(l) = c.locals.iter().rev().find(|l| l.surface == *n) {
                    return Ok((Term::Hole(l.unique.clone()), c.clone()));
                }
                let u = self.fresh(n);
                let c2 = c.bind_value(
                    n,
                    u.clone(),
                    ty.clone(),
                    Rc::new(V::Neutral { head: format!("?{}", u), spine: Vec::new() }),
                );
                Ok((Term::Hole(u), c2))
            }

            Term::Var(x) => {
                if let Some((_, u, _)) = lam.iter().rev().find(|(m, _, _)| m == x) {
                    return Ok((Term::Var(u.clone()), c.clone()));
                }
                let g = self
                    .g
                    .get(x)
                    .ok_or_else(|| format!("not a pattern: unknown constant `{}`", x))?;
                if !self.conv(&g.ty, ty) {
                    return Err(format!(
                        "pattern constant `{}` has type `{}`, but `{}` was expected",
                        x,
                        self.disp(&g.ty),
                        self.disp(ty)
                    ));
                }
                Ok((Term::Var(x.clone()), c.clone()))
            }

            Term::Type => {
                if !self.conv(&Rc::new(V::Type), ty) {
                    return Err(format!(
                        "pattern constant `Type` has type `Type`, but `{}` was expected",
                        self.disp(ty)
                    ));
                }
                Ok((Term::Type, c.clone()))
            }

            Term::Endpoint(b) => {
                if !self.conv(&self.i_val(), ty) {
                    return Err(format!(
                        "pattern constant `{}` has type `I`, but `{}` was expected",
                        if *b { "1" } else { "0" },
                        self.disp(ty)
                    ));
                }
                Ok((Term::Endpoint(*b), c.clone()))
            }

            Term::Ascribe(t, _) => self.check_pattern(c, t, ty, lam),

            // A lambda pattern `\i. P` against a Π type: bind the binder at
            // the domain and check the body against the codomain. Inside, the
            // binder is a bound pattern variable matching the fresh rigid the
            // matcher will introduce.
            Term::Lambda { binder, annot: None, body } => match &**ty {
                V::Pi { binder: pb, dom, cod, env } => {
                    let u = self.fresh(binder);
                    let c2 = c.rigid(binder, u.clone(), dom.clone());
                    let codv = self.eval(&env.extend(pb, self.rigid_value(&u)), cod);
                    let lam2 = lam
                        .iter()
                        .cloned()
                        .chain(std::iter::once((binder.clone(), u.clone(), dom.clone())))
                        .collect::<Vec<_>>();
                    let (body_e, c3) = self.check_pattern(&c2, body, &codv, &lam2)?;
                    Ok((Term::Lambda { binder: u, annot: None, body: Box::new(body_e) }, c3))
                }
                other => Err(format!(
                    "not a pattern: lambda pattern against non-Π type `{}`",
                    self.disp(other)
                )),
            },

            Term::Lambda { .. } => {
                Err("not a pattern: annotated lambda pattern".to_string())
            }

            Term::App(..) | Term::PApp { .. } => {
                let (head, args) = flatten_pat(p);
                match head {
                    Term::Hole(n) => {
                        if let Some((_, u, _)) = lam.iter().rev().find(|(m, _, _)| m == n) {
                            if args.is_empty() {
                                return Ok((Term::Var(u.clone()), c.clone()));
                            }
                            return Err(miller_error(p));
                        }
                        if args.is_empty() {
                            if let Some(l) = c.locals.iter().rev().find(|l| l.surface == *n) {
                                return Ok((Term::Hole(l.unique.clone()), c.clone()));
                            }
                            let u = self.fresh(n);
                            let c2 = c.bind_value(
                                n,
                                u.clone(),
                                ty.clone(),
                                Rc::new(V::Neutral { head: u.clone(), spine: Vec::new() }),
                            );
                            return Ok((Term::Hole(u), c2));
                        }
                        // A higher-order (Miller) hole `?F x1 … xn`: the `xk`
                        // must be distinct variables bound by enclosing lambda
                        // patterns, and `F` gets the type
                        // `forall x1 : T1. … forall xn : Tn. T`.
                        let mut spec: Vec<(String, String, Rc<V>)> = Vec::new();
                        for (is_papp, a) in args {
                            if is_papp {
                                return Err(miller_error(p));
                            }
                            let Term::Var(x) = a else { return Err(miller_error(p)) };
                            let Some((_, u, t)) = lam.iter().rev().find(|(m, _, _)| m == x)
                            else {
                                return Err(miller_error(p));
                            };
                            if spec.iter().any(|(m, _, _)| m == x) {
                                return Err(miller_error(p));
                            }
                            spec.push((x.clone(), u.clone(), t.clone()));
                        }
                        // No enclosing lambda binder may escape through the
                        // hole's type unless it is one of the hole's arguments.
                        let ty_t = self.quote_roundtrip(ty);
                        for (m, u, _) in lam {
                            if !spec.iter().any(|(bm, _, _)| bm == m) && occurs(u, &ty_t) {
                                return Err(format!(
                                    "not a pattern: `{}` (the pattern variable `{}` would escape the hole)",
                                    p, m
                                ));
                            }
                        }
                        let mut cur = ty.clone();
                        for (_, u, t) in spec.iter().rev() {
                            let cod_t = self.quote_roundtrip(&cur);
                            cur = Rc::new(V::Pi {
                                binder: u.clone(),
                                dom: t.clone(),
                                cod: Rc::new(cod_t),
                                env: c.env.clone(),
                            });
                        }
                        let uf = self.fresh(n);
                        let c2 = c.bind_value(
                            n,
                            uf.clone(),
                            cur.clone(),
                            Rc::new(V::Neutral { head: format!("?{}", uf), spine: Vec::new() }),
                        );
                        let mut term = Term::Hole(uf);
                        for (_, u, _) in spec {
                            term = Term::App(Box::new(term), Box::new(Term::Var(u)));
                        }
                        Ok((term, c2))
                    }
                    Term::Var(h) => {
                        let owned: Vec<Term>;
                        let args: Vec<(bool, &Term)> = if h == "hcomp" {
                            let surface: Vec<&Term> = args.iter().map(|(_, a)| *a).collect();
                            owned = self.hcomp_pattern_args(&surface)?;
                            owned.iter().map(|t| (false, t)).collect()
                        } else {
                            args
                        };
                        let mismatch = |cur: &Rc<V>| {
                            format!(
                                "pattern `{}` has type `{}`, but `{}` was expected",
                                p,
                                self.disp(cur),
                                self.disp(ty)
                            )
                        };
                        let (cur_term, c_walked, cur) = self.walk_spine(h, &args, c, lam)?;
                        if !self.conv(&cur, ty) {
                            // First-order unification on the Compare
                            // quotations: a flexible pattern hole meeting a
                            // term is solved, provided the term only mentions
                            // variables bound earlier.
                            let cur_t = self.quote_compare(&cur);
                            let ty_t = self.quote_compare(ty);
                            let mut sols = Vec::new();
                            if !self.unify(&cur_t, &ty_t, &mut sols) {
                                return Err(mismatch(&cur));
                            }
                            // Solved holes become let-defined in the pattern
                            // context; re-walk the spine so later pattern
                            // variables get types computed from the solutions.
                            let mut c2 = c.clone();
                            for (name, sol) in &sols {
                                let Some(l) =
                                    c_walked.locals.iter().rev().find(|l| &l.unique == name)
                                else {
                                    continue;
                                };
                                let v = self.eval(&c_walked.env, &holes_to_vars(sol));
                                c2 = c2.bind_value(&l.surface, l.unique.clone(), l.ty.clone(), v);
                            }
                            let (cur_term, c, cur) = self.walk_spine(h, &args, &c2, lam)?;
                            if !self.conv(&cur, ty) {
                                return Err(mismatch(&cur));
                            }
                            return Ok((cur_term, c));
                        }
                        Ok((cur_term, c_walked))
                    }
                    _ => Err("not a pattern".to_string()),
                }
            }

            Term::Eq(a, b) => {
                let (a_e, _) = self.infer(c, a)?;
                let (b_e, _) = self.infer(c, b)?;
                Ok((Term::Eq(Box::new(a_e), Box::new(b_e)), c.clone()))
            }

            Term::Sys(_) => Err("not a pattern: system".to_string()),

            Term::Pair { fst, snd, .. } => match &**ty {
                V::Sigma { binder, dom, cod, env } => {
                    let (fst_e, c2) = self.check_pattern(c, fst, dom, lam)?;
                    let fv = self.pat_value(&c2, &fst_e);
                    let codv = self.eval(&env.extend(binder, fv), cod);
                    let (snd_e, c3) = self.check_pattern(&c2, snd, &codv, lam)?;
                    Ok((
                        Term::Pair { fst: Box::new(fst_e), fst_annot: None, snd: Box::new(snd_e) },
                        c3,
                    ))
                }
                other => Err(format!(
                    "pair pattern against non-Σ type `{}`",
                    self.disp(other)
                )),
            },

            _ => Err("not a pattern".to_string()),
        }
    }

    /// First-order unification on Compare quotations, used to type rule
    /// patterns. Flexible pattern holes (`Term::Hole`) are solved against the
    /// term they meet, subject to an occurs check and a scope check: the
    /// solution may only mention the hole's own bound variables and globals.
    fn unify(&self, a: &Term, b: &Term, sols: &mut Vec<(String, Term)>) -> bool {
        if a == b {
            return true;
        }
        match (a, b) {
            (Term::Var(x), Term::Var(y)) => x == y,
            (Term::Type, Term::Type) => true,
            (Term::Hole(h), _) => self.solve_hole(h, &[], &[], b, sols),
            (_, Term::Hole(h)) => self.solve_hole(h, &[], &[], a, sols),
            (Term::App(..), _)
            | (_, Term::App(..))
            | (Term::PApp { .. }, _)
            | (_, Term::PApp { .. }) => {
                let (ha, arga) = flatten_pat(a);
                let (hb, argb) = flatten_pat(b);
                match (ha, hb) {
                    (Term::Hole(x), _) => self.solve_spine(x, &arga, b, sols),
                    (_, Term::Hole(y)) => self.solve_spine(y, &argb, a, sols),
                    (Term::Var(x), Term::Var(y)) if x == y && arga.len() == argb.len() => {
                        arga
                            .iter()
                            .zip(argb)
                            .all(|(xa, xb)| xa.0 == xb.0 && self.unify(xa.1, xb.1, sols))
                    }
                    _ => false,
                }
            }
            (Term::Lambda { body: ba, .. }, Term::Lambda { body: bb, .. }) => {
                self.unify(ba, bb, sols)
            }
            (
                Term::Forall { annot: aa, body: ba, .. },
                Term::Forall { annot: ab, body: bb, .. },
            ) => {
                self.unify_opt(aa, ab, sols) && self.unify(ba, bb, sols)
            }
            (
                Term::Exists { annot: aa, body: ba, .. },
                Term::Exists { annot: ab, body: bb, .. },
            ) => {
                self.unify_opt(aa, ab, sols) && self.unify(ba, bb, sols)
            }
            (Term::Arrow(x1, y1), Term::Arrow(x2, y2)) => {
                self.unify(x1, x2, sols) && self.unify(y1, y2, sols)
            }
            (Term::Eq(a1, b1), Term::Eq(a2, b2)) => {
                self.unify(a1, a2, sols) && self.unify(b1, b2, sols)
            }
            (
                Term::Pair { fst: f1, snd: s1, .. },
                Term::Pair { fst: f2, snd: s2, .. },
            ) => self.unify(f1, f2, sols) && self.unify(s1, s2, sols),
            (Term::Sys(b1), Term::Sys(b2)) => {
                b1.len() == b2.len()
                    && b1.iter().zip(b2).all(|((f1, t1), (f2, t2))| {
                        self.unify(f1, f2, sols) && self.unify(t1, t2, sols)
                    })
            }
            _ => false,
        }
    }

    fn unify_opt(
        &self,
        a: &Option<Box<Term>>,
        b: &Option<Box<Term>>,
        sols: &mut Vec<(String, Term)>,
    ) -> bool {
        match (a, b) {
            (None, None) => true,
            (Some(x), Some(y)) => self.unify(x, y, sols),
            _ => false,
        }
    }

    fn solve_spine(
        &self,
        h: &str,
        args: &[(bool, &Term)],
        w: &Term,
        sols: &mut Vec<(String, Term)>,
    ) -> bool {
        let mut names: Vec<String> = Vec::new();
        for (is_papp, a) in args {
            if *is_papp {
                return false;
            }
            let Term::Var(x) = a else { return false };
            if names.iter().any(|m| m == x) {
                return false;
            }
            names.push(x.clone());
        }
        self.solve_hole(h, args, &names, w, sols)
    }

    fn solve_hole(
        &self,
        h: &str,
        args: &[(bool, &Term)],
        names: &[String],
        w: &Term,
        sols: &mut Vec<(String, Term)>,
    ) -> bool {
        if let Some((_, sol)) = sols.iter().find(|(m, _)| m == h) {
            let arg_terms: Vec<Term> = args.iter().map(|(_, a)| (*a).clone()).collect();
            let applied = beta_apply(sol, &arg_terms);
            return self.unify(&applied, w, sols);
        }
        if hole_occurs(h, w) {
            return false;
        }
        let free = free_vars(w);
        for v in free {
            if names.iter().any(|m| m == &v) {
                continue;
            }
            if self.g.get(&v).is_some() {
                continue;
            }
            return false;
        }
        let mut sol = w.clone();
        for name in names.iter().rev() {
            sol = Term::Lambda { binder: name.clone(), annot: None, body: Box::new(sol) };
        }
        sols.push((h.to_owned(), sol));
        true
    }

    /// Walk the arguments of a constant-head spine pattern, checking each
    /// against the corresponding domain and threading the context.
    fn walk_spine(
        &self,
        h: &str,
        args: &[(bool, &Term)],
        c0: &Ctx,
        lam: &[(String, String, Rc<V>)],
    ) -> Result<(Term, Ctx, Rc<V>), String> {
        let g = self
            .g
            .get(h)
            .ok_or_else(|| format!("not a pattern: unknown constant `{}`", h))?;
        let mut c = c0.clone();
        let mut cur = g.ty.clone();
        let mut cur_term = Term::Var(h.to_string());
        let mut guard_face: Option<Rc<V>> = None;
        for (idx, (_, q)) in args.iter().enumerate() {
            let next = match &*cur {
                V::Pi { binder, dom, cod, env } => {
                    let before = c.locals.len();
                    let (q_e, c2) = self.check_pattern(&c, q, dom, lam)?;
                    let qv = self.pat_value(&c2, &q_e);
                    let c2 = match (h == "hcomp" && idx == 2, &guard_face) {
                        (true, Some(phi)) => c2.guard_from(before, phi),
                        _ => c2,
                    };
                    let c2 = if h == "hcomp" && idx == 1 {
                        guard_face = Some(qv.clone());
                        c2.mark_face_from(before)
                    } else {
                        c2
                    };
                    let next_ty = self.eval(&env.extend(binder, qv), cod);
                    c = c2;
                    cur_term = Term::App(Box::new(cur_term), Box::new(q_e));
                    next_ty
                }
                V::PathP { line, left, right } => {
                    let (q_e, c2) = self.check_pattern(&c, q, &self.i_val(), lam)?;
                    let qv = self.pat_value(&c2, &q_e);
                    let next_ty = self.apply(line.clone(), qv);
                    c = c2;
                    cur_term = Term::PApp {
                        path: Box::new(cur_term),
                        arg: Box::new(q_e),
                        left: Box::new(self.quote(left, &mut Vec::new(), Mode::Roundtrip)),
                        right: Box::new(self.quote(right, &mut Vec::new(), Mode::Roundtrip)),
                    };
                    next_ty
                }
                other => {
                    return Err(format!(
                        "cannot apply the pattern constant `{}` to `{}`",
                        h,
                        self.disp(other)
                    ))
                }
            };
            cur = next;
        }
        Ok((cur_term, c, cur))
    }

    fn pat_value(&self, c: &Ctx, p: &Term) -> Rc<V> {
        self.eval(&c.env, &holes_to_vars(p))
    }

    fn hcomp_pattern_args(&self, args: &[&Term]) -> Result<Vec<Term>, String> {
        if args.len() < 3 {
            return Err(
                "not a pattern: `hcomp` must be applied to a type, a system `\\i. [...]`, and a base"
                    .to_string(),
            );
        }
        let (binder, bs) = match args[1] {
            Term::Lambda { binder, annot: None, body } => match &**body {
                Term::Sys(bs) => (binder, bs),
                _ => return Err("not a pattern: `hcomp` needs a system `\\i. [...]`".to_string()),
            },
            _ => return Err("not a pattern: `hcomp` needs a system `\\i. [...]`".to_string()),
        };
        let (face, system) = match bs.as_slice() {
            [] => (Term::Endpoint(false), Term::Hole(self.fresh("_system"))),
            [(f @ Term::Hole(_), b)] => (
                f.clone(),
                Term::Lambda { binder: binder.clone(), annot: None, body: Box::new(b.clone()) },
            ),
            [_] => {
                return Err("not a pattern: the face of a system pattern must be a hole `?phi`"
                    .to_string())
            }
            _ => {
                return Err("not a pattern: a system pattern has at most one branch".to_string())
            }
        };
        let mut out = vec![args[0].clone(), face, system];
        out.extend(args[2..].iter().map(|a| (*a).clone()));
        Ok(out)
    }

    fn check_rule_boundary(
        &self,
        name: &str,
        c: &Ctx,
        pats: &[Term],
        rhs: &Term,
    ) -> Result<(), String> {
        let mut holes: Vec<(usize, String)> = Vec::new();
        for (idx, p) in pats.iter().enumerate() {
            let mut found = Vec::new();
            papp_holes(p, &mut found);
            for h in found {
                if !holes.iter().any(|(_, m)| *m == h) {
                    holes.push((idx, h));
                }
            }
        }
        if holes.is_empty() {
            return Ok(());
        }
        let args: Vec<Term> = pats.iter().map(holes_to_vars).collect();
        let lhs_t = app_terms(name, &args);
        for (idx, j) in &holes {
            let is_free = matches!(
                c.env.lookup(j).as_deref(),
                Some(V::Neutral { spine, .. }) if spine.is_empty()
            );
            if !is_free {
                continue;
            }
            let surface = c
                .locals
                .iter()
                .rev()
                .find(|l| l.unique == *j)
                .map(|l| l.surface.clone())
                .unwrap_or_else(|| strip_unique(j).to_string());
            for e in [false, true] {
                let f = if e { Formula::one() } else { Formula::zero() };
                let env = c.env.extend(j, Rc::new(V::Formula(f)));
                let lhs = self.eval(&env, &lhs_t);
                let rhs_v = self.eval(&env, rhs);
                if self.conv(&lhs, &rhs_v) {
                    continue;
                }
                let mut msg = format!(
                    "boundary mismatch at `{} = {}`: rule gives `{}`, but the endpoint reduces to `{}`",
                    surface,
                    if e { 1 } else { 0 },
                    self.nf(&rhs_v),
                    self.nf(&lhs)
                );
                if let Some(ctor) = self.stuck_constructor(name, &lhs, *idx) {
                    msg.push_str(&format!(" (declare the rule for `{}` first)", ctor));
                }
                return Err(msg);
            }
        }
        Ok(())
    }

    fn stuck_constructor(&self, name: &str, lhs: &Rc<V>, idx: usize) -> Option<String> {
        let V::Neutral { head, spine } = &**lhs else { return None };
        if head != name {
            return None;
        }
        let Some(Elim::App(arg)) = spine.get(idx) else { return None };
        let V::Neutral { head: ctor, .. } = &**arg else { return None };
        let g = self.g.get(ctor)?;
        if g.value.is_some() || g.builtin.is_some() {
            return None;
        }
        Some(ctor.clone())
    }

    fn run_side_conditions(&self, c: &Ctx, t: &Term) -> Result<(), String> {
        if self.trusted {
            return Ok(());
        }
        let (head, args) = flatten_spine(t);
        if let Term::Var(h) = head {
            if let Some(g) = self.g.get(h) {
                if let Some(b) = g.builtin {
                    if let Some((n, f)) = b.side {
                        if args.len() == n {
                            let vals: Vec<Rc<V>> =
                                args.iter().map(|a| self.eval(&c.env, a)).collect();
                            return f(self, c, &vals);
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

// ------------------------------------------------------------- elaboration

/// Check one statement against the current globals and (for axioms and
/// definitions) extend them. Returns a human-readable summary.
pub fn elaborate(
    g: &mut Globals,
    stmt: Stmt,
    goals: &mut Vec<(String, Rc<V>)>,
) -> Result<String, String> {
    match stmt {
        Stmt::Axiom { name, ty } => {
            let tyv = {
                let k = Kernel::new(g);
                let (ty_e, _) = k.infer_type(&Ctx::new(), &ty)?;
                goals.extend(k.take_goals());
                k.eval(&Env::default(), &ty_e)
            };
            g.insert(Global {
                name: name.clone(),
                ty: tyv,
                value: None,
                rules: Vec::new(),
                builtin: None,
            })?;
            Ok(format!("axiom {} : {}", name, ty))
        }

        Stmt::Definition { name, ty, value } => {
            let (tyv, vv) = {
                let k = Kernel::new(g);
                let (ty_e, _) = k.infer_type(&Ctx::new(), &ty)?;
                let tyv = k.eval(&Env::default(), &ty_e);
                let v_e = k.check(&Ctx::new(), &value, &tyv)?;
                let vv = k.eval(&Env::default(), &v_e);
                goals.extend(k.take_goals());
                (tyv, vv)
            };
            g.insert(Global {
                name: name.clone(),
                ty: tyv,
                value: Some(vv),
                rules: Vec::new(),
                builtin: None,
            })?;
            Ok(format!("let {} : {}", name, ty))
        }

        Stmt::Panic => Err("panic".to_string()),

        Stmt::Rule { name, patterns, rhs } => {
            let (pats, rhs_e) = {
                let result = (|| -> Result<(Vec<Term>, Term), String> {
                    let mut k = Kernel::new(g);
                    let gl = g
                        .get(&name)
                        .ok_or_else(|| format!("rule head `{}` is not declared", name))?;
                    let mut cur = gl.ty.clone();
                    let mut c = Ctx::new();
                    let mut pats = Vec::new();
                    let surface: Vec<Term> = if name == "hcomp" {
                        let refs: Vec<&Term> = patterns.iter().collect();
                        k.hcomp_pattern_args(&refs)?
                    } else {
                        patterns.clone()
                    };
                    let mut guard_face: Option<Rc<V>> = None;
                    for (idx, p) in surface.iter().enumerate() {
                        let (binder, dom, cod, env) = match &*cur {
                            V::Pi { binder, dom, cod, env } => {
                                (binder.clone(), dom.clone(), cod.clone(), env.clone())
                            }
                            other => {
                                return Err(format!(
                                    "too many patterns: `{}` does not take another argument of type `{}`",
                                    name,
                                    k.disp(other)
                                ))
                            }
                        };
                        let before = c.locals.len();
                        let (p_e, c2) = k.check_pattern(&c, p, &dom, &[])?;
                        let pv = k.pat_value(&c2, &p_e);
                        let c2 = match (name == "hcomp" && idx == 2, &guard_face) {
                            (true, Some(phi)) => c2.guard_from(before, phi),
                            _ => c2,
                        };
                        let c2 = if name == "hcomp" && idx == 1 {
                            guard_face = Some(pv.clone());
                            c2.mark_face_from(before)
                        } else {
                            c2
                        };
                        cur = k.eval(&env.extend(&binder, pv), &cod);
                        c = c2;
                        pats.push(p_e);
                    }
                    // Rule right-hand sides are trusted: Kan side conditions
                    // are skipped (a rule such as `rec … (hcomp D phi u u0) :=
                    // hcomp A phi (…) (rec … u0)` is only well-formed because
                    // the matched `hcomp` was). Path endpoint checks still run.
                    k.trusted = true;
                    let rhs_e = k.check(&c, &rhs, &cur)?;
                    k.trusted = false;
                    k.check_rule_boundary(&name, &c, &pats, &rhs_e)?;
                    Ok((pats, rhs_e))
                })()
                .map_err(|e| format!("in rule `{}`: {}", name, e));
                result?
            };
            g.add_rule(&name, Rule { patterns: pats, rhs: rhs_e })?;
            Ok(format!(
                "rule {} {} := {}",
                name,
                patterns.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(" "),
                rhs
            ))
        }

        Stmt::Eval { term } => {
            let k = Kernel::new(g);
            let (t_e, ty) = k.infer(&Ctx::new(), &term)?;
            let v = k.eval(&Env::default(), &t_e);
            Ok(format!("eval {} : {}  ≡  {}", term, k.disp(&ty), k.nf(&v)))
        }

        Stmt::Check { term, ty } => {
            let k = Kernel::new(g);
            let (ty_e, _) = k.infer_type(&Ctx::new(), &ty)?;
            let tyv = k.eval(&Env::default(), &ty_e);
            k.check(&Ctx::new(), &term, &tyv)?;
            Ok(format!("check {} : {}", term, ty))
        }
    }
}

// ---------------------------------------------------------------- helpers

const KAN_FORMS: &[&str] = &["hcomp", "hfill", "comp"];

const GLUE_FORMS: &[&str] = &["Glue", "glue", "unglue"];

fn glue_form_error(name: &str) -> String {
    match name {
        "Glue" => "`Glue` must be applied to a type and a system `[phi |-> [T, e], …]`".to_string(),
        "glue" => "cannot infer the type of `glue`; check it against a `Glue` type".to_string(),
        _ => "`unglue` must be applied to an element of a `Glue` type".to_string(),
    }
}

fn kan_form_arity(name: &str) -> usize {
    if name == "hfill" { 4 } else { 3 }
}

fn kan_form_error(name: &str) -> String {
    match name {
        "hfill" => "`hfill` must be applied to a type, a system `\\i. [...]`, a base, and an interval".to_string(),
        "comp" => "`comp` must be applied to a line of types, a system `\\i. [...]`, and a base".to_string(),
        _ => format!("`{}` must be applied to a type, a system `\\i. [...]`, and a base", name),
    }
}

fn not_a_face(f: &Term) -> String {
    format!(
        "`{}` is not a face; faces are `true`, `false`, `r = 0`, `r = 1`, `/\\` and `\\/`",
        f
    )
}

fn app_terms(head: &str, args: &[Term]) -> Term {
    let mut t = Term::Var(head.to_string());
    for a in args {
        t = Term::App(Box::new(t), Box::new(a.clone()));
    }
    t
}

fn strip_unique(name: &str) -> &str {
    name.split('@').next().unwrap_or(name)
}

fn binder_name(scope: &Scope, binder: &str, mode: Mode) -> String {
    match mode {
        Mode::Display => {
            let mut name = strip_unique(binder).to_string();
            while scope.iter().any(|(_, p)| *p == name) {
                name.push('\'');
            }
            name
        }
        _ => format!("#{}", scope.len()),
    }
}

fn papp_holes(t: &Term, out: &mut Vec<String>) {
    match t {
        Term::PApp { path, arg, .. } => {
            papp_holes(path, out);
            match &**arg {
                Term::Hole(h) => {
                    if !out.contains(h) {
                        out.push(h.clone());
                    }
                }
                other => papp_holes(other, out),
            }
        }
        Term::App(f, a) | Term::Eq(f, a) => {
            papp_holes(f, out);
            papp_holes(a, out);
        }
        Term::Lambda { body, .. } => papp_holes(body, out),
        Term::Ascribe(t, _) => papp_holes(t, out),
        Term::Pair { fst, snd, .. } => {
            papp_holes(fst, out);
            papp_holes(snd, out);
        }
        Term::Sys(bs) => {
            for (_, b) in bs {
                papp_holes(b, out);
            }
        }
        _ => {}
    }
}

/// Flatten `f a b ..` (and path applications) into `(head, [(is_papp, a), b ..])`.
fn flatten_pat<'a>(t: &'a Term) -> (&'a Term, Vec<(bool, &'a Term)>) {
    let mut cur = t;
    let mut args = Vec::new();
    loop {
        match cur {
            Term::App(f, a) => {
                args.push((false, &**a));
                cur = f;
            }
            Term::PApp { path, arg, .. } => {
                args.push((true, &**arg));
                cur = path;
            }
            _ => break,
        }
    }
    args.reverse();
    (cur, args)
}

/// Flatten `f a b ..` into `(f, [a, b, ..])`.
fn flatten_spine<'a>(t: &'a Term) -> (&'a Term, Vec<&'a Term>) {
    let mut cur = t;
    let mut args = Vec::new();
    while let Term::App(f, a) = cur {
        args.push(&**a);
        cur = f;
    }
    args.reverse();
    (cur, args)
}

fn spine_args_of<'a>(t: &'a Term, head: &str) -> Option<Vec<&'a Term>> {
    let (h, args) = flatten_spine(t);
    if let Term::Var(v) = h {
        if v == head {
            return Some(args);
        }
    }
    None
}

fn try_eta(t: &Term, binder: &str) -> Option<Term> {
    match t {
        Term::App(f, a) => {
            if let Term::Var(x) = &**a {
                if x == binder && !occurs(binder, f) {
                    return Some((**f).clone());
                }
            }
            None
        }
        Term::PApp { path, arg, .. } => {
            if let Term::Var(x) = &**arg {
                if x == binder && !occurs(binder, path) {
                    return Some((**path).clone());
                }
            }
            None
        }
        _ => None,
    }
}

fn holes_to_vars(t: &Term) -> Term {
    match t {
        Term::Hole(x) => Term::Var(x.clone()),
        Term::App(f, a) => {
            Term::App(Box::new(holes_to_vars(f)), Box::new(holes_to_vars(a)))
        }
        Term::PApp { path, arg, left, right } => Term::PApp {
            path: Box::new(holes_to_vars(path)),
            arg: Box::new(holes_to_vars(arg)),
            left: Box::new(holes_to_vars(left)),
            right: Box::new(holes_to_vars(right)),
        },
        Term::Eq(a, b) => Term::Eq(Box::new(holes_to_vars(a)), Box::new(holes_to_vars(b))),
        Term::Pair { fst, fst_annot, snd } => Term::Pair {
            fst: Box::new(holes_to_vars(fst)),
            fst_annot: fst_annot.clone(),
            snd: Box::new(holes_to_vars(snd)),
        },
        Term::Ascribe(t, ann) => {
            Term::Ascribe(Box::new(holes_to_vars(t)), ann.clone())
        }
        Term::Sys(bs) => Term::Sys(
            bs.iter().map(|(f, b)| (holes_to_vars(f), holes_to_vars(b))).collect(),
        ),
        Term::FaceAnd(a, b) => {
            Term::FaceAnd(Box::new(holes_to_vars(a)), Box::new(holes_to_vars(b)))
        }
        Term::FaceOr(a, b) => {
            Term::FaceOr(Box::new(holes_to_vars(a)), Box::new(holes_to_vars(b)))
        }
        other => other.clone(),
    }
}

/// Does `name` occur free in `t`?
fn occurs(name: &str, t: &Term) -> bool {
    match t {
        Term::Var(x) => x == name,
        Term::Type | Term::Hole(_) | Term::Endpoint(_) => false,
        Term::App(f, a) | Term::FaceAnd(f, a) | Term::FaceOr(f, a) => {
            occurs(name, f) || occurs(name, a)
        }
        Term::PApp { path, arg, left, right } => {
            occurs(name, path)
                || occurs(name, arg)
                || occurs(name, left)
                || occurs(name, right)
        }
        Term::Eq(f, a) => occurs(name, f) || occurs(name, a),
        Term::Arrow(f, a) => occurs(name, f) || occurs(name, a),
        Term::Ascribe(t, ty) => occurs(name, t) || occurs(name, ty),
        Term::Lambda { binder, annot, body }
        | Term::Forall { binder, annot, body }
        | Term::Exists { binder, annot, body } => {
            annot.as_deref().map(|a| occurs(name, a)).unwrap_or(false)
                || (*binder != name && occurs(name, body))
        }
        Term::Let { binder, annot, value, body } => {
            annot.as_deref().map(|a| occurs(name, a)).unwrap_or(false)
                || occurs(name, value)
                || (*binder != name && occurs(name, body))
        }
        Term::Pair { fst, fst_annot, snd } => {
            occurs(name, fst)
                || occurs(name, snd)
                || fst_annot.as_deref().map(|a| occurs(name, a)).unwrap_or(false)
        }
        Term::Sys(bs) => bs.iter().any(|(f, b)| occurs(name, f) || occurs(name, b)),
    }
}

fn miller_error(p: &Term) -> String {
    format!(
        "not a pattern: `{}` (holes may only be applied to distinct bound variables)",
        p
    )
}

fn has_hole(t: &Term) -> bool {
    match t {
        Term::Hole(_) => true,
        Term::App(f, a)
        | Term::Eq(f, a)
        | Term::Arrow(f, a)
        | Term::FaceAnd(f, a)
        | Term::FaceOr(f, a) => has_hole(f) || has_hole(a),
        Term::PApp { path, arg, left, right } => {
            has_hole(path) || has_hole(arg) || has_hole(left) || has_hole(right)
        }
        Term::Ascribe(t, ty) => has_hole(t) || has_hole(ty),
        Term::Lambda { annot, body, .. }
        | Term::Forall { annot, body, .. }
        | Term::Exists { annot, body, .. } => {
            annot.as_deref().map(has_hole).unwrap_or(false) || has_hole(body)
        }
        Term::Let { annot, value, body, .. } => {
            annot.as_deref().map(has_hole).unwrap_or(false)
                || has_hole(value)
                || has_hole(body)
        }
        Term::Pair { fst, fst_annot, snd } => {
            has_hole(fst)
                || has_hole(snd)
                || fst_annot.as_deref().map(has_hole).unwrap_or(false)
        }
        Term::Sys(bs) => bs.iter().any(|(f, b)| has_hole(f) || has_hole(b)),
        Term::Var(_) | Term::Type | Term::Endpoint(_) => false,
    }
}

/// Does the hole `?h` occur in `t`?
fn hole_occurs(h: &str, t: &Term) -> bool {
    match t {
        Term::Hole(x) => x == h,
        Term::App(f, a) => hole_occurs(h, f) || hole_occurs(h, a),
        Term::PApp { path, arg, left, right } => {
            hole_occurs(h, path)
                || hole_occurs(h, arg)
                || hole_occurs(h, left)
                || hole_occurs(h, right)
        }
        Term::Eq(f, a) | Term::Arrow(f, a) | Term::FaceAnd(f, a) | Term::FaceOr(f, a) => {
            hole_occurs(h, f) || hole_occurs(h, a)
        }
        Term::Ascribe(t, ty) => hole_occurs(h, t) || hole_occurs(h, ty),
        Term::Lambda { annot, body, .. }
        | Term::Forall { annot, body, .. }
        | Term::Exists { annot, body, .. } => {
            annot.as_deref().map(|a| hole_occurs(h, a)).unwrap_or(false)
                || hole_occurs(h, body)
        }
        Term::Let { annot, value, body, .. } => {
            annot.as_deref().map(|a| hole_occurs(h, a)).unwrap_or(false)
                || hole_occurs(h, value)
                || hole_occurs(h, body)
        }
        Term::Pair { fst, fst_annot, snd } => {
            hole_occurs(h, fst)
                || hole_occurs(h, snd)
                || fst_annot.as_deref().map(|a| hole_occurs(h, a)).unwrap_or(false)
        }
        Term::Sys(bs) => bs.iter().any(|(f, b)| hole_occurs(h, f) || hole_occurs(h, b)),
        Term::Var(_) | Term::Type | Term::Endpoint(_) => false,
    }
}

/// The free `Var` names of `t`.
fn free_vars(t: &Term) -> Vec<String> {
    let mut out = Vec::new();
    fn go(t: &Term, bound: &[String], out: &mut Vec<String>) {
        match t {
            Term::Var(x) => {
                if !bound.iter().any(|b| b == x) && !out.iter().any(|b| b == x) {
                    out.push(x.clone());
                }
            }
            Term::Hole(_) | Term::Type | Term::Endpoint(_) => {}
            Term::App(f, a)
            | Term::Eq(f, a)
            | Term::Arrow(f, a)
            | Term::FaceAnd(f, a)
            | Term::FaceOr(f, a) => {
                go(f, bound, out);
                go(a, bound, out);
            }
            Term::PApp { path, arg, left, right } => {
                go(path, bound, out);
                go(arg, bound, out);
                go(left, bound, out);
                go(right, bound, out);
            }
            Term::Ascribe(t, ty) => {
                go(t, bound, out);
                go(ty, bound, out);
            }
            Term::Lambda { annot, body, .. }
            | Term::Forall { annot, body, .. }
            | Term::Exists { annot, body, .. } => {
                if let Some(a) = annot.as_deref() {
                    go(a, bound, out);
                }
                let mut bound2 = bound.to_vec();
                bound2.push(binder_name_of(t).to_string());
                go(body, &bound2, out);
            }
            Term::Let { annot, value, body, binder } => {
                if let Some(a) = annot.as_deref() {
                    go(a, bound, out);
                }
                go(value, bound, out);
                let mut bound2 = bound.to_vec();
                bound2.push(binder.clone());
                go(body, &bound2, out);
            }
            Term::Pair { fst, fst_annot, snd } => {
                go(fst, bound, out);
                if let Some(a) = fst_annot.as_deref() {
                    go(a, bound, out);
                }
                go(snd, bound, out);
            }
            Term::Sys(bs) => {
                for (f, b) in bs {
                    go(f, bound, out);
                    go(b, bound, out);
                }
            }
        }
    }
    go(t, &[], &mut out);
    out
}

fn binder_name_of(t: &Term) -> &str {
    match t {
        Term::Lambda { binder, .. } | Term::Forall { binder, .. } | Term::Exists { binder, .. } => {
            binder
        }
        _ => unreachable!(),
    }
}

/// Substitute `x := replacement` in `t`, renaming binders that would capture
/// free variables of `replacement`.
fn subst_term(t: &Term, x: &str, replacement: &Term) -> Term {
    let needs_rename = |binder: &str| -> bool {
        binder != x && free_vars(replacement).iter().any(|v| v == binder)
    };
    match t {
        Term::Var(y) => {
            if y == x {
                replacement.clone()
            } else {
                t.clone()
            }
        }
        Term::Hole(_) | Term::Type | Term::Endpoint(_) => t.clone(),
        Term::FaceAnd(f, a) => Term::FaceAnd(
            Box::new(subst_term(f, x, replacement)),
            Box::new(subst_term(a, x, replacement)),
        ),
        Term::FaceOr(f, a) => Term::FaceOr(
            Box::new(subst_term(f, x, replacement)),
            Box::new(subst_term(a, x, replacement)),
        ),
        Term::App(f, a) => Term::App(
            Box::new(subst_term(f, x, replacement)),
            Box::new(subst_term(a, x, replacement)),
        ),
        Term::PApp { path, arg, left, right } => Term::PApp {
            path: Box::new(subst_term(path, x, replacement)),
            arg: Box::new(subst_term(arg, x, replacement)),
            left: Box::new(subst_term(left, x, replacement)),
            right: Box::new(subst_term(right, x, replacement)),
        },
        Term::Eq(f, a) => {
            Term::Eq(Box::new(subst_term(f, x, replacement)), Box::new(subst_term(a, x, replacement)))
        }
        Term::Arrow(f, a) => Term::Arrow(
            Box::new(subst_term(f, x, replacement)),
            Box::new(subst_term(a, x, replacement)),
        ),
        Term::Ascribe(t2, ty) => {
            Term::Ascribe(Box::new(subst_term(t2, x, replacement)), Box::new(subst_term(ty, x, replacement)))
        }
        Term::Lambda { binder, annot, body } => {
            let (binder, body) = subst_binder(binder, body, x, replacement, &needs_rename);
            Term::Lambda { binder, annot: annot.as_ref().map(|a| Box::new(subst_term(a, x, replacement))), body: Box::new(body) }
        }
        Term::Forall { binder, annot, body } => {
            let (binder, body) = subst_binder(binder, body, x, replacement, &needs_rename);
            Term::Forall { binder, annot: annot.as_ref().map(|a| Box::new(subst_term(a, x, replacement))), body: Box::new(body) }
        }
        Term::Exists { binder, annot, body } => {
            let (binder, body) = subst_binder(binder, body, x, replacement, &needs_rename);
            Term::Exists { binder, annot: annot.as_ref().map(|a| Box::new(subst_term(a, x, replacement))), body: Box::new(body) }
        }
        Term::Let { binder, annot, value, body } => {
            let annot_e = annot.as_ref().map(|a| Box::new(subst_term(a, x, replacement)));
            let value_e = subst_term(value, x, replacement);
            if binder == x {
                Term::Let {
                    binder: binder.clone(),
                    annot: annot_e,
                    value: Box::new(value_e),
                    body: Box::new((**body).clone()),
                }
            } else if needs_rename(binder) {
                let fresh = format!("{}'", binder);
                let body_renamed = subst_term(body, binder, &Term::Var(fresh.clone()));
                let inner = subst_term(&body_renamed, x, replacement);
                Term::Let {
                    binder: fresh,
                    annot: annot_e,
                    value: Box::new(value_e),
                    body: Box::new(inner),
                }
            } else {
                let inner = subst_term(body, x, replacement);
                Term::Let {
                    binder: binder.clone(),
                    annot: annot_e,
                    value: Box::new(value_e),
                    body: Box::new(inner),
                }
            }
        }
        Term::Pair { fst, fst_annot, snd } => Term::Pair {
            fst: Box::new(subst_term(fst, x, replacement)),
            fst_annot: fst_annot.as_ref().map(|a| Box::new(subst_term(a, x, replacement))),
            snd: Box::new(subst_term(snd, x, replacement)),
        },
        Term::Sys(bs) => Term::Sys(
            bs.iter()
                .map(|(f, b)| (subst_term(f, x, replacement), subst_term(b, x, replacement)))
                .collect(),
        ),
    }
}

fn subst_binder(
    binder: &str,
    body: &Term,
    x: &str,
    replacement: &Term,
    needs_rename: &impl Fn(&str) -> bool,
) -> (String, Term) {
    if binder == x {
        (binder.to_string(), body.clone())
    } else if needs_rename(binder) {
        let fresh = format!("{}'", binder);
        let body_renamed = subst_term(body, binder, &Term::Var(fresh.clone()));
        (fresh, subst_term(&body_renamed, x, replacement))
    } else {
        (binder.to_string(), subst_term(body, x, replacement))
    }
}

/// Build the lambda application `sol x1 … xn` (with the `xk` as terms) and
/// beta-reduce it.
fn beta_apply(sol: &Term, args: &[Term]) -> Term {
    let mut t = sol.clone();
    for a in args {
        let a = a.clone();
        t = match t {
            Term::Lambda { binder, annot: _, body } => subst_term(&body, &binder, &a),
            other => Term::App(Box::new(other), Box::new(a)),
        };
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::Lexer;

    fn kernel(src: &str) -> Globals {
        let stmts = crate::tt::ProofParser::new()
            .parse(Lexer::new(src))
            .expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        for s in stmts {
            elaborate(&mut g, s, &mut goals).expect("checks");
        }
        g
    }

    #[test]
    fn shadowing_distinguishes_binders() {
        let g = kernel(
            "axiom A : Type; \
             let t1 : A -> A -> A := \\x. \\x. x; \
             let t2 : A -> A -> A := \\x. \\y. x; \
             let t3 : A -> A -> A := \\x. \\y. y;",
        );
        let k = Kernel::new(&g);
        let v1 = g.get("t1").unwrap().value.clone().unwrap();
        let v2 = g.get("t2").unwrap().value.clone().unwrap();
        let v3 = g.get("t3").unwrap().value.clone().unwrap();
        assert!(!k.conv(&v1, &v2));
        assert!(k.conv(&v1, &v3));
        assert!(k.conv(&v2, &v2));
    }

    #[test]
    fn eta_ident() {
        let g = kernel(
            "axiom A : Type; \
             let t1 : A -> A := \\x. x; \
             let t2 : A -> A := \\y. y; \
             axiom f : A -> A; \
             let t3 : A -> A := \\x. f x;",
        );
        let k = Kernel::new(&g);
        let v1 = g.get("t1").unwrap().value.clone().unwrap();
        let v2 = g.get("t2").unwrap().value.clone().unwrap();
        let v3 = g.get("t3").unwrap().value.clone().unwrap();
        let f_neutral = Rc::new(V::Neutral { head: "f".to_string(), spine: Vec::new() });
        assert!(k.conv(&v1, &v2));
        assert!(k.conv(&v3, &f_neutral));
    }

    #[test]
    fn path_endpoints_of_rigid_compute() {
        kernel(
            "axiom A : Type; \
             axiom a : A; \
             axiom b : A; \
             axiom refl : forall A : Type. forall a : A. a = a; \
             axiom p : a = b; \
             check refl A a : p 0 = a; \
             check refl A b : p 1 = b;",
        );
    }

    #[test]
    fn sigma_eta() {
        kernel(
            "axiom A : Type; \
             axiom P : A -> Type; \
             axiom refl : forall A : Type. forall a : A. a = a; \
             axiom s : exists x : A. P x; \
             check refl (exists x : A. P x) s : s = [first A P s, second A P s];",
        );
    }

    #[test]
    fn eq_elaborates_to_pathp() {
        kernel(
            "axiom A : Type; \
             axiom a : A; \
             axiom refl : forall A : Type. forall a : A. a = a; \
             check refl A a : a = a; \
             check refl A a : PathP (\\i. A) a a;",
        );
    }

    fn rigid(name: &str) -> Rc<V> {
        Rc::new(V::Neutral { head: name.to_string(), spine: Vec::new() })
    }

    #[test]
    fn face_clauses() {
        let g = Globals::with_builtins();
        let k = Kernel::new(&g);
        let i = rigid("i");
        let fi = Formula::atom(&k, i.clone());
        let neg_i = Rc::new(V::Formula(fi.neg()));
        let max = Rc::new(V::Formula(fi.max(&fi.neg())));

        let unsat = Ctx::new().assume(Rc::clone(&i)).assume(neg_i.clone());
        assert!(k.face_clauses(&unsat).is_empty());

        let excluded = Ctx::new().assume(max.clone());
        assert_eq!(k.face_clauses(&excluded).len(), 2);

        assert_eq!(k.face_clauses(&Ctx::new()).len(), 1);
        assert!(k.face_clauses(&Ctx::new())[0].is_empty());
    }

    #[test]
    fn entails_cases() {
        let g = Globals::with_builtins();
        let k = Kernel::new(&g);
        let i = rigid("i");
        let j = rigid("j");
        let fi = Formula::atom(&k, i.clone());
        let fj = Formula::atom(&k, j.clone());
        let max_ij = Rc::new(V::Formula(fi.max(&fj)));
        let min_ij = Rc::new(V::Formula(fi.min(&fj)));
        let excluded = Rc::new(V::Formula(fi.max(&fi.neg())));

        let c_i = Ctx::new().assume(Rc::clone(&i));
        assert!(k.entails(&c_i, &max_ij));

        let c_min = Ctx::new().assume(min_ij);
        assert!(k.entails(&c_min, &Rc::clone(&j)));

        let c_one = Ctx::new().assume(Rc::new(V::Formula(Formula::one())));
        assert!(!k.entails(&c_one, &excluded));

        let c_zero = Ctx::new().assume(Rc::new(V::Formula(Formula::zero())));
        assert!(k.entails(&c_zero, &excluded));
    }

    fn fails(src: &str) -> String {
        let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        for st in stmts {
            if let Err(e) = elaborate(&mut g, st, &mut goals) {
                return e;
            }
        }
        panic!("expected an error");
    }

    const NAT: &str = "axiom Nat : Type; \
         axiom zero : Nat; \
         axiom succ : Nat -> Nat; \
         axiom p : zero = succ zero; \
         let refl : forall A : Type. forall a : A. a = a := \\A. \\a. \\i. a;";

    #[test]
    fn conv_ctx_under_face() {
        let g = kernel(NAT);
        let k = Kernel::new(&g);
        let parse = |s: &str| {
            crate::tt::TermParser::new().parse(crate::lexer::Lexer::new(s)).expect("parses")
        };
        let i = rigid("i");
        let env = Env::default().extend("i", i.clone());
        let ends = k.eval(&env, &parse("[neg i |-> zero, i |-> succ zero]"));
        assert!(matches!(&*ends, V::Sys(bs) if bs.len() == 2));
        let zero = k.eval(&Env::default(), &parse("zero"));
        assert!(!k.conv(&zero, &ends));
        let c = Ctx::new().assume(Rc::new(V::Formula(Formula::atom(&k, i).neg())));
        assert!(k.conv_ctx(&c, &zero, &ends));
    }

    #[test]
    fn systems_reduce_on_true_faces() {
        let g = kernel(NAT);
        let k = Kernel::new(&g);
        let parse = |s: &str| {
            crate::tt::TermParser::new().parse(crate::lexer::Lexer::new(s)).expect("parses")
        };
        let i = rigid("i");
        let env = Env::default().extend("i", i);
        assert_eq!(k.nf(&k.eval(&env, &parse("[0 |-> succ zero, 1 |-> zero]"))), "zero");
        assert_eq!(k.nf(&k.eval(&env, &parse("[0 |-> succ zero, i |-> zero]"))), "zero");
        assert_eq!(k.nf(&k.eval(&env, &parse("[i |-> [neg i |-> zero, i |-> p i]]"))), "p i");
        assert_eq!(k.nf(&k.eval(&env, &parse("[]"))), "[]");
    }

    #[test]
    fn systems_compare_under_their_faces() {
        kernel(&format!(
            "{NAT} check (\\i : I. hcomp (succ zero = succ zero) \
                 (\\k. [i = 1 |-> (refl Nat (succ zero) : p i = succ zero)]) \
                 (refl Nat (succ zero))) : I -> succ zero = succ zero;"
        ));
        let e = fails(&format!(
            "{NAT} check (\\i : I. hcomp (zero = zero) \
                 (\\k. [i = 1 |-> (refl Nat zero : p i = zero)]) \
                 (refl Nat zero)) : I -> zero = zero;"
        ));
        assert!(e.contains("type mismatch"), "{e}");
    }

    #[test]
    fn systems_must_cover_and_cohere() {
        let e = fails(&format!("{NAT} check (\\i : I. [i = 1 |-> zero, i = 0 |-> zero]) : I -> Nat;"));
        assert!(e.contains("do not cover the context"), "{e}");
        let e = fails(&format!(
            "{NAT} check (\\i : I. hcomp Nat (\\j. [i = 1 |-> zero, i = 1 |-> succ zero]) zero) : I -> Nat;"
        ));
        assert!(e.contains("system branches disagree on `i = 1`"), "{e}");
        let e = fails(&format!("{NAT} check (\\i : I. hcomp Nat (\\j. [j = 1 |-> zero]) zero) : I -> Nat;"));
        assert!(e.contains("must not depend on `j`"), "{e}");
        let e = fails(&format!("{NAT} eval [true |-> zero];"));
        assert!(e.contains("cannot infer the type of a system"), "{e}");
        let e = fails(&format!("{NAT} eval hcomp Nat;"));
        assert!(e.contains("must be applied to a type, a system"), "{e}");
        kernel(&format!(
            "{NAT} check (\\i : I. hcomp Nat (\\j. [i = 0 \\/ i = 1 |-> [i = 0 |-> zero, i = 1 |-> p j]]) \
                 (hcomp Nat (\\j. [i = 0 |-> zero, i = 1 |-> zero]) zero)) : I -> Nat;"
        ));
    }

    #[test]
    fn guarded_rule_variables() {
        let src = format!(
            "{NAT} axiom f : Nat -> Nat; \
             rule f (hcomp Nat (\\i. [?phi |-> ?u i]) ?x) := hcomp Nat (\\i. [phi |-> f (u i)]) (f x);"
        );
        kernel(&src);
        let e = fails(&format!(
            "{NAT} axiom f : Nat -> Nat; \
             rule f (hcomp Nat (\\i. [?phi |-> ?u i]) ?x) := u 1;"
        ));
        assert!(e.contains("is only defined on the face"), "{e}");
        let e = fails(&format!(
            "{NAT} axiom f : Nat -> Nat; \
             rule f (hcomp Nat (\\i. [?phi |-> ?u i, ?psi |-> ?v i]) ?x) := x;"
        ));
        assert!(e.contains("at most one branch"), "{e}");
    }

    #[test]
    fn faces_use_paper_notation() {
        kernel(&format!(
            "{NAT} check (\\i : I. \\j : I. hcomp Nat \
                 (\\k. [(i = 1) /\\ (j = 0) |-> p i, false |-> succ zero]) (p (min i (neg j)))) \
                 : I -> I -> Nat;"
        ));
        let e = fails(&format!("{NAT} check (\\i : I. hcomp Nat (\\k. [i |-> zero]) zero) : I -> Nat;"));
        assert!(e.contains("`i` is an interval, not a face; write `i = 0` or `i = 1`"), "{e}");
        let e = fails(&format!("{NAT} check (\\i : I. \\j : I. hcomp Nat (\\k. [i = j |-> zero]) zero) : I -> I -> Nat;"));
        assert!(e.contains("must have the form `r = 0` or `r = 1`"), "{e}");
        let e = fails(&format!("{NAT} check hcomp Nat (\\k. [zero |-> zero]) zero : Nat;"));
        assert!(e.contains("is not a face"), "{e}");
        let e = fails(&format!("{NAT} check (\\i : I. i = 0 \\/ i = 1) : I -> I;"));
        assert!(e.contains("faces may only appear on the left of `|->`"), "{e}");
        let e = fails(&format!(
            "{NAT} axiom f : Nat -> Nat; \
             rule f (hcomp Nat (\\i. [?phi = 1 |-> ?u i]) ?x) := x;"
        ));
        assert!(e.contains("must be a hole"), "{e}");
        kernel(&format!(
            "{NAT} axiom true : Nat; check (\\i : I. hcomp Nat (\\k. [true |-> true]) true) : I -> Nat;"
        ));
        kernel(&format!("{NAT} check p 0 : Nat; check refl Nat (p 1) : p 1 = succ zero;"));
    }

    #[test]
    fn hcomp_displays_in_surface_form() {
        let g = kernel(&format!(
            "{NAT} let s : I -> Nat := \\i. hcomp Nat (\\j. [i = 0 |-> zero, i = 1 |-> p j]) zero;"
        ));
        let k = Kernel::new(&g);
        let v = g.get("s").unwrap().value.clone().unwrap();
        assert_eq!(
            k.disp(&v),
            "\\ i . hcomp Nat (\\ j . [ i = 0 |-> zero, i = 1 |-> p j ]) zero"
        );
    }

    const TRUNC: &str = "axiom Nat : Type; \
         axiom zero : Nat; \
         axiom succ : Nat -> Nat; \
         axiom Trunc : Type -> Type; \
         axiom tin : forall A : Type. A -> Trunc A; \
         axiom squash : forall A : Type. forall x : Trunc A. forall y : Trunc A. x = y; \
         let isProp : Type -> Type := \\A. forall x : A. forall y : A. x = y; \
         axiom Trunc_rec : forall A : Type. forall B : Type. isProp B -> (A -> B) -> Trunc A -> B;";

    const QUOT: &str = "let isSet : Type -> Type := \\A. forall x : A. forall y : A. \
             forall p : x = y. forall q : x = y. p = q; \
         axiom Quot : forall A : Type. (A -> A -> Type) -> Type; \
         axiom class : forall A : Type. forall R : A -> A -> Type. A -> Quot A R; \
         axiom eq : forall A : Type. forall R : A -> A -> Type. \
             forall a : A. forall b : A. R a b -> class A R a = class A R b; \
         axiom qsquash : forall A : Type. forall R : A -> A -> Type. isSet (Quot A R); \
         axiom Quot_rec : forall A : Type. forall R : A -> A -> Type. forall B : Type. \
             isSet B -> forall f : A -> B. \
             (forall a : A. forall b : A. R a b -> f a = f b) -> Quot A R -> B;";

    const QUOT_CLASS: &str = "rule Quot_rec ?A ?R ?B ?sB ?f ?feq (class ?A ?R ?a) := f a;";
    const QUOT_EQ: &str = "rule Quot_rec ?A ?R ?B ?sB ?f ?feq (eq ?A ?R ?a ?b ?r ?i) := feq a b r i;";

    fn eval_src(k: &Kernel, src: &str) -> Rc<V> {
        let t = crate::tt::TermParser::new().parse(Lexer::new(src)).expect("parses");
        let (t_e, _) = k.infer(&Ctx::new(), &t).expect("checks");
        k.eval(&Env::default(), &t_e)
    }

    #[test]
    fn boundary_check_trunc() {
        kernel(&format!(
            "{TRUNC} rule Trunc_rec ?A ?B ?h ?f (tin ?A ?a) := f a; \
             rule Trunc_rec ?A ?B ?h ?f (squash ?A ?x ?y ?j) := \
                 h (Trunc_rec A B h f x) (Trunc_rec A B h f y) j;"
        ));
        let e = fails(&format!(
            "{TRUNC} axiom bad_rec : forall A : Type. (A -> Nat) -> Trunc A -> Nat; \
             rule bad_rec ?A ?f (tin ?A ?a) := f a; \
             rule bad_rec ?A ?f (squash ?A ?x ?y ?j) := zero;"
        ));
        assert!(e.contains("in rule `bad_rec`: boundary mismatch at `j = 0`"), "{e}");
        assert!(e.contains("rule gives `zero`"), "{e}");
    }

    #[test]
    fn boundary_check_two_dimensional() {
        kernel(&format!(
            "{QUOT} {QUOT_CLASS} {QUOT_EQ} \
             rule Quot_rec ?A ?R ?B ?sB ?f ?feq (qsquash ?A ?R ?x ?y ?p ?q ?i ?j) := \
                 sB (Quot_rec A R B sB f feq x) (Quot_rec A R B sB f feq y) \
                    (\\k. Quot_rec A R B sB f feq (p k)) (\\k. Quot_rec A R B sB f feq (q k)) i j;"
        ));
        let e = fails(&format!(
            "{QUOT} {QUOT_CLASS} {QUOT_EQ} \
             rule Quot_rec ?A ?R ?B ?sB ?f ?feq (qsquash ?A ?R ?x ?y ?p ?q ?i ?j) := \
                 hcomp B (\\k. [i = 0 |-> Quot_rec A R B sB f feq (p j), \
                                i = 1 |-> Quot_rec A R B sB f feq (q j)]) \
                     (Quot_rec A R B sB f feq (p j));"
        ));
        assert!(e.contains("boundary mismatch at `j = 0`"), "{e}");
    }

    #[test]
    fn boundary_check_wants_point_rules_first() {
        let e = fails(&format!("{QUOT} {QUOT_EQ}"));
        assert!(e.contains("boundary mismatch at `i = 0`"), "{e}");
        assert!(e.contains("(declare the rule for `class` first)"), "{e}");
    }

    #[test]
    fn path_application_patterns_match() {
        let g = kernel(&format!(
            "{TRUNC} rule Trunc_rec ?A ?B ?h ?f (tin ?A ?a) := f a; \
             rule Trunc_rec ?A ?B ?h ?f (squash ?A ?x ?y ?j) := \
                 h (Trunc_rec A B h f x) (Trunc_rec A B h f y) j; \
             axiom x : Trunc Nat; axiom y : Trunc Nat; axiom r : I;"
        ));
        let k = Kernel::new(&g);
        let pat = &g.get("Trunc_rec").unwrap().rules[1].patterns[4];
        let mut binds = Vec::new();
        let v = eval_src(&k, "squash Nat x y r");
        assert!(k.match_elim(pat, &Elim::App(v), &mut binds, &[]));
        let j = binds.iter().find(|(n, _)| n.starts_with("j@")).expect("binds j");
        assert!(k.conv(&j.1, &rigid("r")));
        let mut binds = Vec::new();
        let v = eval_src(&k, "tin Nat zero");
        assert!(!k.match_elim(pat, &Elim::App(v), &mut binds, &[]));
    }

    #[test]
    fn top_level_path_pattern_fires_at_variable() {
        let g = kernel(
            "axiom Nat : Type; axiom zero : Nat; \
             axiom S : Type; axiom base : S; axiom loop : base = base; \
             axiom g : S -> Nat; \
             rule g base := zero; \
             rule g (loop ?j) := zero; \
             axiom k : I;",
        );
        let k = Kernel::new(&g);
        assert_eq!(k.nf(&eval_src(&k, "g (loop k)")), "zero");
    }
}
