use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{Stmt, Term};
use crate::interval::Formula;

// ----------------------------------------------------------------- values

#[derive(Clone, Default)]
pub struct Env(Vec<(String, Rc<V>)>);

impl Env {
    fn lookup(&self, x: &str) -> Option<Rc<V>> {
        self.0.iter().rev().find(|(n, _)| n == x).map(|(_, v)| v.clone())
    }
    fn extend(&self, x: &str, v: Rc<V>) -> Env {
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
}

impl Ctx {
    pub fn new() -> Ctx {
        Ctx { env: Env::default(), locals: Vec::new() }
    }

    pub fn bind_value(&self, surface: &str, unique: String, ty: Rc<V>, value: Rc<V>) -> Ctx {
        let mut locals = self.locals.clone();
        locals.push(Local { surface: surface.to_string(), unique: unique.clone(), ty });
        Ctx { env: self.env.extend(&unique, value), locals }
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
    /// From stage 3: disables Kan side conditions inside rule RHSs.
    #[allow(dead_code)]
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

            Term::Hole(x) => {
                Rc::new(V::Neutral { head: format!("?{}", x), spine: Vec::new() })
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

            Term::Lambda { binder, annot: _, body } => Rc::new(V::Lam {
                binder: binder.clone(),
                body: Rc::new((**body).clone()),
                env: env.clone(),
            }),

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

    fn apply(&self, f: Rc<V>, a: Rc<V>) -> Rc<V> {
        match &*f {
            V::Lam { binder, body, env } => self.eval(&env.extend(binder, a), body),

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

    fn apply_path_value(&self, pv: Rc<V>, av: Rc<V>, left: Rc<V>, right: Rc<V>) -> Rc<V> {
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
                        .all(|(p, e)| self.match_elim(p, e, &mut binds))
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

    fn match_elim(&self, p: &Term, e: &Elim, binds: &mut Vec<(String, Rc<V>)>) -> bool {
        match (p, e) {
            (Term::PApp { arg, .. }, Elim::PApp { arg: a, .. }) => self.match_pat(arg, a, binds),
            (Term::PApp { .. }, _) | (_, Elim::PApp { .. }) => false,
            (_, Elim::App(v)) => self.match_pat(p, v, binds),
        }
    }

    fn match_pat(&self, pat: &Term, val: &Rc<V>, binds: &mut Vec<(String, Rc<V>)>) -> bool {
        match pat {
            Term::Hole(n) => self.bind_hole(n, val, binds),

            Term::Var(x) => match &**val {
                V::Neutral { head, spine } => head == x && spine.is_empty(),
                V::Formula(f) if x == "i0" => f.is_zero(),
                V::Formula(f) if x == "i1" => f.is_one(),
                _ => false,
            },

            Term::Type => matches!(&**val, V::Type),

            Term::Ascribe(t, _) => self.match_pat(t, val, binds),

            Term::App(..) | Term::PApp { .. } => {
                let (head, args) = flatten_pat(pat);
                match head {
                    Term::Hole(n) => self.bind_hole(n, val, binds),
                    // An elaborated `a = b` pattern is the spine
                    // `PathP line left right`; match its endpoints.
                    Term::Var(h) if h == "PathP" && args.len() == 3 => match &**val {
                        V::PathP { left, right, .. } => {
                            self.match_pat(args[1].1, left, binds)
                                && self.match_pat(args[2].1, right, binds)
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
                                            self.match_pat(p, arg, binds)
                                        }
                                        (false, Elim::App(v)) => self.match_pat(p, v, binds),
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
                    self.match_pat(a, left, binds) && self.match_pat(b, right, binds)
                }
                _ => false,
            },

            Term::Pair { fst, snd, .. } => match &**val {
                V::Pair(x, y) => self.match_pat(fst, x, binds) && self.match_pat(snd, y, binds),
                _ => false,
            },

            _ => false,
        }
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
                let name = binder_name(scope, binder, mode);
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
                let name = binder_name(scope, binder, mode);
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
                    if let V::Lam { binder, body, env } = &**line {
                        let name = binder_name(scope, binder, mode);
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

            V::Lam { binder, body, env } => {
                let name = binder_name(scope, binder, mode);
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
        let mut v = Rc::new(V::Neutral {
            head: head.to_string(),
            spine: spine.to_vec(),
        });
        let mut scope2 = scope.clone();
        let mut printed = Vec::new();
        for k in 0..missing {
            let h = self.fresh("#eta");
            let p = format!("#{}", scope.len() + k);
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

    pub fn conv(&self, a: &Rc<V>, b: &Rc<V>) -> bool {
        self.quote(a, &mut Vec::new(), Mode::Compare)
            == self.quote(b, &mut Vec::new(), Mode::Compare)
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
                        Ok((Term::App(Box::new(f_e), Box::new(a_e)), ty))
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
                let r = Rc::new(V::Neutral { head: u.clone(), spine: Vec::new() });
                let c2 = c.bind_value(binder, u.clone(), dom.clone(), r);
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
                let r = Rc::new(V::Neutral { head: u.clone(), spine: Vec::new() });
                let c2 = c.bind_value(binder, u.clone(), dom.clone(), r);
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
                    let r = Rc::new(V::Neutral { head: u.clone(), spine: Vec::new() });
                    let codv = self.eval(&env.extend(pb, r.clone()), cod);
                    let c2 = c.bind_value(binder, u.clone(), dom.clone(), r);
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
                        (Formula::zero(), Rc::clone(left), "i0"),
                        (Formula::one(), Rc::clone(right), "i1"),
                    ];
                    for (e, endp, name) in endpoints {
                        let v = self.eval(
                            &c2.env.extend(&u, Rc::new(V::Formula(e))),
                            &body_e,
                        );
                        if !self.conv(&v, &endp) {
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
                        if !self.conv(&annv, dom) {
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
                if self.conv(&tv, ty) {
                    Ok(Term::Ascribe(Box::new(t2_e), Box::new(ann_e)))
                } else {
                    Err(self.fail(c, format!(
                        "ascription `{}` does not match expected type `{}`",
                        self.disp(&tv),
                        self.disp(ty)
                    )))
                }
            }

            _ => {
                let (t_e, it) = self.infer(c, t)?;
                if self.conv(&it, ty) {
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

    fn check_pattern(&self, c: &Ctx, p: &Term, ty: &Rc<V>) -> Result<(Term, Ctx), String> {
        match p {
            Term::Hole(n) => {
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
                Ok((Term::Hole(u), c2))
            }

            Term::Var(x) => {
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

            Term::Ascribe(t, _) => self.check_pattern(c, t, ty),

            Term::App(..) | Term::PApp { .. } => {
                let (head, args) = flatten_pat(p);
                match head {
                    Term::Hole(n) => {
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
                        Ok((Term::Hole(u), c2))
                    }
                    Term::Var(h) => {
                        let g = self
                            .g
                            .get(h)
                            .ok_or_else(|| format!("not a pattern: unknown constant `{}`", h))?;
                        let mut c = c.clone();
                        let mut cur = g.ty.clone();
                        let mut cur_term = Term::Var(h.clone());
                        for (_, q) in &args {
                            let next = match &*cur {
                                V::Pi { binder, dom, cod, env } => {
                                    let (q_e, c2) = self.check_pattern(&c, q, dom)?;
                                    let qv = self.pat_value(&c2, &q_e);
                                    let next_ty = self.eval(&env.extend(binder, qv), cod);
                                    c = c2;
                                    cur_term =
                                        Term::App(Box::new(cur_term), Box::new(q_e));
                                    next_ty
                                }
                                V::PathP { line, left, right } => {
                                    let (q_e, c2) =
                                        self.check_pattern(&c, q, &self.i_val())?;
                                    let qv = self.pat_value(&c2, &q_e);
                                    let next_ty = self.apply(line.clone(), qv);
                                    c = c2;
                                    cur_term = Term::PApp {
                                        path: Box::new(cur_term),
                                        arg: Box::new(q_e),
                                        left: Box::new(
                                            self.quote(left, &mut Vec::new(), Mode::Roundtrip),
                                        ),
                                        right: Box::new(
                                            self.quote(right, &mut Vec::new(), Mode::Roundtrip),
                                        ),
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
                        if !self.conv(&cur, ty) {
                            return Err(format!(
                                "pattern `{}` has type `{}`, but `{}` was expected",
                                p,
                                self.disp(&cur),
                                self.disp(ty)
                            ));
                        }
                        Ok((cur_term, c))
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
                    let (fst_e, c2) = self.check_pattern(c, fst, dom)?;
                    let fv = self.pat_value(&c2, &fst_e);
                    let codv = self.eval(&env.extend(binder, fv), cod);
                    let (snd_e, c3) = self.check_pattern(&c2, snd, &codv)?;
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

    fn pat_value(&self, c: &Ctx, p: &Term) -> Rc<V> {
        self.eval(&c.env, &holes_to_vars(p))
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

        Stmt::Rule { name, patterns, rhs } => {
            let (pats, rhs_e) = {
                let result = (|| -> Result<(Vec<Term>, Term), String> {
                    let k = Kernel::new(g);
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
                        let (p_e, c2) = k.check_pattern(&c, p, &dom)?;
                        let pv = k.pat_value(&c2, &p_e);
                        cur = k.eval(&env.extend(&binder, pv), &cod);
                        c = c2;
                        pats.push(p_e);
                    }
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
}
