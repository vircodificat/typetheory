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
    When(Rc<V>),
    Formula(Formula),
    Lam { binder: String, body: Rc<Term>, env: Env, face: Option<Rc<V>> },
    Pair(Rc<V>, Rc<V>),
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
        locals.push(Local { surface: surface.to_string(), unique: unique.clone(), ty });
        Ctx {
            env: self.env.extend(&unique, value),
            locals,
            faces: self.faces.clone(),
        }
    }

    pub fn rigid(&self, surface: &str, unique: String, ty: Rc<V>) -> Ctx {
        let r = Rc::new(V::Neutral { head: unique.clone(), spine: Vec::new() });
        let c = self.bind_value(surface, unique, ty.clone(), r);
        match &*ty {
            V::When(phi) => c.assume(phi.clone()),
            _ => c,
        }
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
        Kernel { g, goals: RefCell::new(Vec::new()), trusted: false }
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

            Term::Lambda { binder, annot, body } => {
                let face = annot.as_ref().and_then(|a| match &*self.eval(env, a) {
                    V::When(phi) => Some(phi.clone()),
                    _ => None,
                });
                Rc::new(V::Lam {
                    binder: binder.clone(),
                    body: Rc::new((**body).clone()),
                    env: env.clone(),
                    face,
                })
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

    pub fn apply(&self, f: Rc<V>, a: Rc<V>) -> Rc<V> {
        match &*f {
            V::Lam { binder, body, env, .. } => self.eval(&env.extend(binder, a), body),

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
        match (p, e) {
            (Term::PApp { arg, .. }, Elim::PApp { arg: a, .. }) => {
                self.match_pat(arg, a, binds, lam)
            }
            (Term::PApp { .. }, _) | (_, Elim::PApp { .. }) => false,
            (_, Elim::App(v)) => self.match_pat(p, v, binds, lam),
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
        // A closed constant pattern (e.g. `i0`, `Type`, or a global with a
        // value) can also match by evaluating it and comparing.
        if !has_hole(pat) {
            let v = self.eval(&Env::default(), &holes_to_vars(pat));
            return self.conv(&v, val);
        }
        false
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
                    V::Formula(f) if x == "i0" => f.is_zero(),
                    V::Formula(f) if x == "i1" => f.is_one(),
                    _ => false,
                }
            }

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

            V::When(phi) => {
                let phi_t = self.quote(phi, scope, mode);
                Term::App(Box::new(Term::Var("when".to_string())), Box::new(phi_t))
            }

            V::Formula(f) => {
                if f.is_zero() {
                    return Term::Var("i0".to_string());
                }
                if f.is_one() {
                    return Term::Var("i1".to_string());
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

            V::Lam { binder, body, env, face: Some(phi) } if !display => {
                let name = self.binder_name(scope, binder, mode);
                let annot = Some(Box::new(self.quote(&V::When(phi.clone()), scope, mode)));
                let body_v = self.eval(&env.extend(binder, self.always_value()), body);
                let body_t = match (mode, self.face_formula(phi)) {
                    (Mode::Compare, Some(f)) => {
                        let mut t = Term::Var("#system".to_string());
                        for cl in f.satisfiable_clauses() {
                            let part = self.quote(&self.restrict(&body_v, &cl), scope, mode);
                            t = Term::App(Box::new(t), Box::new(part));
                        }
                        t
                    }
                    _ => self.quote(&body_v, scope, mode),
                };
                Term::Lambda { binder: name, annot, body: Box::new(body_t) }
            }

            V::Lam { binder, body, env, .. } => {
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

    fn always_value(&self) -> Rc<V> {
        Rc::new(V::Neutral { head: "always".to_string(), spine: Vec::new() })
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
                    if matches!(&*l.ty, V::When(_)) {
                        return Ok((Term::Var("always".to_string()), l.ty.clone()));
                    }
                    Ok((Term::Var(l.unique.clone()), l.ty.clone()))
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
                let (f_e, ft) = self.infer(c, f)?;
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
                let c2 = match &*self.eval(&c.env, &a_e) {
                    V::When(phi) => c.assume(phi.clone()),
                    _ => c.clone(),
                };
                let (b_e, s2) = self.infer_type(&c2, b)?;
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
                    let face_annot = match &**dom {
                        V::When(_) => {
                            Some(Box::new(self.quote(dom, &mut Vec::new(), Mode::Roundtrip)))
                        }
                        _ => None,
                    };
                    Ok(Term::Lambda { binder: u, annot: face_annot, body: Box::new(body_e) })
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
                        (Formula::zero(), Rc::clone(left), "i0"),
                        (Formula::one(), Rc::clone(right), "i1"),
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

            _ if matches!(&**ty, V::When(_)) => {
                let psi = match &**ty {
                    V::When(psi) => psi.clone(),
                    _ => unreachable!(),
                };
                let (_, it) = self.infer(c, t)?;
                if !matches!(&*it, V::When(_)) {
                    return Err(self.fail(c, format!(
                        "type mismatch: expected `{}`, but `{}` has type `{}`",
                        self.disp(ty),
                        t,
                        self.disp(&it)
                    )));
                }
                if !self.entails(c, &psi) {
                    return Err(self.fail(
                        c,
                        format!("face `{}` does not hold here", self.disp(&psi)),
                    ));
                }
                Ok(Term::Var("always".to_string()))
            }

            _ => {
                let (t_e, it) = self.infer(c, t)?;
                if self.conv_ctx(c, &it, ty) {
                    Ok(self.eta_partial(t_e, ty))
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
            V::When(_) => Ok(Sort::SSet),
            V::Formula(_) | V::Lam { .. } | V::Pair(..) => {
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
        for (_, q) in args {
            let next = match &*cur {
                V::Pi { binder, dom, cod, env } => {
                    let (q_e, c2) = self.check_pattern(&c, q, dom, lam)?;
                    let qv = self.pat_value(&c2, &q_e);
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

    fn has_partial_domain(&self, ty: &Rc<V>) -> bool {
        match &**ty {
            V::Pi { binder, dom, cod, env } => {
                matches!(&**dom, V::When(_)) || {
                    let r = self.rigid_value(&self.fresh(binder));
                    self.has_partial_domain(&self.eval(&env.extend(binder, r), cod))
                }
            }
            _ => false,
        }
    }

    fn eta_partial(&self, t: Term, ty: &Rc<V>) -> Term {
        let V::Pi { binder, dom, cod, env } = &**ty else {
            return t;
        };
        if !self.has_partial_domain(ty) {
            return t;
        }
        let u = self.fresh(if binder == "_" { "o" } else { binder });
        let codv = self.eval(&env.extend(binder, self.rigid_value(&u)), cod);
        let (arg, annot) = match &**dom {
            V::When(_) => (
                Term::Var("always".to_string()),
                Some(Box::new(self.quote(dom, &mut Vec::new(), Mode::Roundtrip))),
            ),
            _ => (Term::Var(u.clone()), None),
        };
        let body = self.eta_partial(Term::App(Box::new(t), Box::new(arg)), &codv);
        Term::Lambda { binder: u, annot, body: Box::new(body) }
    }

    fn unheld_face(&self, c: &Ctx, ty: &Rc<V>) -> Option<Rc<V>> {
        match &**ty {
            V::When(phi) => (!self.entails(c, phi)).then(|| phi.clone()),
            V::Pi { binder, dom, cod, env } => {
                let u = self.fresh(binder);
                let codv = self.eval(&env.extend(binder, self.rigid_value(&u)), cod);
                self.unheld_face(&c.rigid(binder, u, dom.clone()), &codv)
            }
            V::Sigma { binder, dom, cod, env } => {
                if let Some(phi) = self.unheld_face(c, dom) {
                    return Some(phi);
                }
                let u = self.fresh(binder);
                let codv = self.eval(&env.extend(binder, self.rigid_value(&u)), cod);
                self.unheld_face(&c.rigid(binder, u, dom.clone()), &codv)
            }
            _ => None,
        }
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
                let tyv = k.eval(&Env::default(), &ty_e);
                if let Some(phi) = k.unheld_face(&Ctx::new(), &tyv) {
                    return Err(format!(
                        "axiom `{}` would assert the face `{}`, which does not hold; \
                         a face can only be assumed by binding a variable of type `when phi`",
                        name,
                        k.disp(&phi)
                    ));
                }
                tyv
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
                    for p in &patterns {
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
                        let (p_e, c2) = k.check_pattern(&c, p, &dom, &[])?;
                        let pv = k.pat_value(&c2, &p_e);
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
        other => other.clone(),
    }
}

/// Does `name` occur free in `t`?
fn occurs(name: &str, t: &Term) -> bool {
    match t {
        Term::Var(x) => x == name,
        Term::Type | Term::Hole(_) => false,
        Term::App(f, a) => occurs(name, f) || occurs(name, a),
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
        Term::App(f, a) | Term::Eq(f, a) | Term::Arrow(f, a) => has_hole(f) || has_hole(a),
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
        Term::Var(_) | Term::Type => false,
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
        Term::Eq(f, a) | Term::Arrow(f, a) => hole_occurs(h, f) || hole_occurs(h, a),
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
        Term::Var(_) | Term::Type => false,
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
            Term::Hole(_) | Term::Type => {}
            Term::App(f, a) | Term::Eq(f, a) | Term::Arrow(f, a) => {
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
        Term::Hole(_) | Term::Type => t.clone(),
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
    fn probe_eta() {
        let g = kernel(
            "axiom Nat : Type; \
             axiom u : forall i : I. when i -> Nat; \
             axiom Q : (forall i : I. when i -> Nat) -> Type;",
        );
        let k = Kernel::new(&g);
        let parse = |s: &str| crate::tt::TermParser::new().parse(crate::lexer::Lexer::new(s)).unwrap();
        let (t1, _) = k.infer(&Ctx::new(), &parse("u")).unwrap();
        let v1 = k.eval(&Env::default(), &t1);
        let t2 = parse("((\\i. \\o. u i o) : forall i : I. when i -> Nat)");
        let (_, t2ty) = k.infer(&Ctx::new(), &t2).unwrap();
        eprintln!("t2 type: {}", k.disp(&t2ty));
        let t2e = k.check(&Ctx::new(), &parse("\\i. \\o. u i o"), &t2ty).unwrap();
        let v2 = k.eval(&Env::default(), &t2e);
        eprintln!("Q-u-arg quote: {}", k.disp(&v1));
        eprintln!("lambda quote (compare): {:?}", k.conv(&v1, &v2));
        eprintln!("quote2: {}", k.disp(&v2));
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
             check refl A a : p i0 = a; \
             check refl A b : p i1 = b;",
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

    #[test]
    fn conv_ctx_under_face() {
        let g = kernel(
            "axiom Nat : Type; \
             axiom zero : Nat; \
             axiom succ : Nat -> Nat; \
             let ends : forall i : I. when (max (neg i) i) -> Nat := \
                 \\i. or (neg i) i (\\o. Nat) (\\o. zero) (\\o. succ zero);",
        );
        let k = Kernel::new(&g);
        let i = rigid("i");
        let ends_i_always = k.eval(
            &Env::default(),
            &crate::tt::TermParser::new()
                .parse(crate::lexer::Lexer::new("ends i always"))
                .expect("parses"),
        );
        let zero = k.eval(
            &Env::default(),
            &crate::tt::TermParser::new()
                .parse(crate::lexer::Lexer::new("zero"))
                .expect("parses"),
        );
        assert!(!k.conv(&zero, &ends_i_always));
        let c = Ctx::new().assume(Rc::new(V::Formula(Formula::atom(&k, i).neg())));
        assert!(k.conv_ctx(&c, &zero, &ends_i_always));
    }

    #[test]
    fn partial_elements_compare_under_their_face() {
        kernel(
            "axiom Nat : Type; \
             axiom zero : Nat; \
             axiom succ : Nat -> Nat; \
             axiom p : zero = succ zero; \
             axiom P : forall i : I. (when i -> Nat) -> Type; \
             check (\\i : I. \\x : P i (\\o. p i). (x : P i (\\o. succ zero))) \
                 : forall i : I. P i (\\o. p i) -> P i (\\o. succ zero);",
        );
        let stmts = crate::tt::ProofParser::new()
            .parse(Lexer::new(
                "axiom Nat : Type; \
                 axiom zero : Nat; \
                 axiom succ : Nat -> Nat; \
                 axiom P : forall i : I. (when i -> Nat) -> Type; \
                 check (\\i : I. \\x : P i (\\o. zero). (x : P i (\\o. succ zero))) \
                     : forall i : I. P i (\\o. zero) -> P i (\\o. succ zero);",
            ))
            .expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        let results: Vec<_> =
            stmts.into_iter().map(|s| elaborate(&mut g, s, &mut goals)).collect();
        assert!(results.last().unwrap().is_err());
    }

    #[test]
    fn partial_elements_are_eta_expanded() {
        kernel(
            "axiom Nat : Type; \
             axiom u : forall i : I. when i -> Nat; \
             axiom Q : (forall i : I. when i -> Nat) -> Type; \
             check (\\x : Q u. (x : Q (\\i. \\o. u i o))) : Q u -> Q u;",
        );
    }

    #[test]
    fn arrow_assumes_its_face() {
        kernel(
            "axiom Nat : Type; \
             axiom zero : Nat; \
             axiom succ : Nat -> Nat; \
             let ends : forall i : I. when (max (neg i) i) -> Nat := \
                 \\i. or (neg i) i (\\o. Nat) (\\o. zero) (\\o. succ zero); \
             check (forall i : I. when (neg i) -> ends i always = zero) : SSet;",
        );
    }

    #[test]
    fn axiom_of_unheld_face_is_rejected() {
        for src in ["axiom b : when i0;", "axiom h : forall i : I. when i;"] {
            let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
            let mut g = Globals::with_builtins();
            let mut goals = Vec::new();
            let r = elaborate(&mut g, stmts.into_iter().next().unwrap(), &mut goals);
            assert!(r.unwrap_err().contains("would assert the face"));
        }
        kernel("axiom h : forall i : I. when i -> when i; axiom t : when i1;");
    }

    #[test]
    fn erasure_of_proof_variables() {
        let g = kernel(
            "axiom Nat : Type; \
             axiom u : forall i : I. when i -> Nat; \
             let t : forall i : I. when i -> Nat := \
                 \\i. \\o. u i o;",
        );
        let k = Kernel::new(&g);
        let v = g.get("t").unwrap().value.clone().unwrap();
        assert_eq!(k.disp(&v), "\\ i . \\ o . u i always");
    }
}
