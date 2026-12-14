//! Bidirectional typechecker (infer/check) and strict (call-by-value)
//! evaluator for the tt core term language.
//!
//! ## Evaluation
//!
//! Evaluation is strict: at an application the operator and the operand are
//! both reduced to values before anything fires. Once the operand is a
//! value, reduction proceeds in this order:
//!
//!   1. beta — `(\x. b) a` reduces to `b[a]`;
//!   2. rewrite rules of the head constant, tried in declaration order,
//!      first match wins;
//!   3. otherwise the spine is stuck, i.e. fully reduced.
//!
//! A value is therefore either `Type`, a lambda, a pair, an equation, a pi
//! type, or a stuck neutral spine headed by a constant / rigid local
//! variable / hole.
//!
//! ## Rules
//!
//! A `rule h p1 .. pn := rhs` attaches a rewrite to the constant `h`.
//! In a pattern, `?x` atoms are holes (pattern variables); every other
//! subterm is a *constant* that must match the (already evaluated)
//! argument exactly. Two holes with the same name must be bound to
//! convertible terms for the rule to apply — this is what makes
//! `rule J ?A ?a ?P ?d ?a (refl ?A ?a) := d` fire only when the type
//! argument `b` of J is the very same `a` and the proof argument is the
//! canonical proof `refl A a`.
//!
//! Holes in a rule's left-hand side bind in its right-hand side: the rhs is
//! evaluated in an environment mapping each hole name to the term it was
//! matched against.
//!
//! Rules are trusted rewrite data; they are not typechecked.
//!
//! ## Checking
//!
//! Standard bidirectional discipline. Conversion is beta-eta-free syntactic
//! equality of normal forms: both sides are fully evaluated (definitions
//! are delta-unfolded during evaluation) and compared up to alpha.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{Stmt, Term};

type R<T> = Result<T, String>;

// ----------------------------------------------------------------- values

/// An evaluation environment: a list of (name, value) bindings, innermost last.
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

/// Values: evaluated (weak head) terms. Types are values too.
pub enum V {
    Type,
    /// A product type. The codomain is kept as a closure: a term plus the
    /// environment it was created in. Whether it was written as an arrow or
    /// a forall does not matter here; quoting normalizes non-dependent
    /// foralls back to arrows.
    Pi { binder: String, dom: Rc<V>, cod: Rc<Term>, env: Env },
    /// A dependent pair (sum) type. Kept exactly like `Pi`: domain value,
    /// codomain as a closure over the binder.
    Sigma { binder: String, dom: Rc<V>, cod: Rc<Term>, env: Env },
    /// `a = b`
    Eq(Rc<V>, Rc<V>),
    Lam { binder: String, body: Rc<Term>, env: Env },
    Pair(Rc<V>, Rc<V>),
    /// A stuck spine: a constant (or a rigid local variable, or a hole)
    /// applied to fully evaluated arguments.
    Neutral { head: String, args: Vec<Rc<V>> },
}

// ---------------------------------------------------------------- globals

/// A trusted rewrite rule: `rule head p1 .. pn := rhs;`
pub struct Rule {
    pub patterns: Vec<Term>,
    pub rhs: Term,
}

pub struct Global {
    pub name: String,
    /// Type as a value.
    pub ty: Rc<V>,
    /// Value, for definitions (axioms have none). Evaluated once, at
    /// declaration time, in the empty environment.
    pub value: Option<Rc<V>>,
    /// Rewrite rules attached to this constant, in declaration order.
    pub rules: Vec<Rule>,
}

#[derive(Default)]
pub struct Globals {
    entries: Vec<Global>,
    index: HashMap<String, usize>,
}

impl Globals {
    pub fn new() -> Globals {
        Globals::default()
    }

    pub fn get(&self, name: &str) -> Option<&Global> {
        self.index.get(name).map(|&i| &self.entries[i])
    }

    fn insert(&mut self, g: Global) -> R<()> {
        if self.index.contains_key(&g.name) {
            return Err(format!("duplicate declaration `{}`", g.name));
        }
        self.index.insert(g.name.clone(), self.entries.len());
        self.entries.push(g);
        Ok(())
    }

    fn add_rule(&mut self, name: &str, rule: Rule) -> R<()> {
        match self.index.get(name) {
            Some(&i) => {
                self.entries[i].rules.push(rule);
                Ok(())
            }
            None => Err(format!("rule head `{}` is not declared", name)),
        }
    }
}

// -------------------------------------------------------------- contexts

/// Local typing context. `env` holds the values the locals evaluate to
/// (rigid neutrals for binders, actual values for `let`-bound names),
/// `locals` their types.
#[derive(Clone)]
pub struct Ctx {
    env: Env,
    locals: Vec<(String, Rc<V>)>,
}

impl Ctx {
    pub fn new() -> Ctx {
        Ctx { env: Env::default(), locals: Vec::new() }
    }

    /// Bind a fresh variable (rigid neutral).
    fn rigid(&self, name: &str, ty: Rc<V>) -> Ctx {
        let mut locals = self.locals.clone();
        locals.push((name.to_owned(), ty));
        Ctx {
            env: self.env.extend(
                name,
                Rc::new(V::Neutral { head: name.to_owned(), args: Vec::new() }),
            ),
            locals,
        }
    }

    /// Bind a `let`-bound variable (transparent definition).
    fn defined(&self, name: &str, ty: Rc<V>, value: Rc<V>) -> Ctx {
        let mut locals = self.locals.clone();
        locals.push((name.to_owned(), ty));
        Ctx { env: self.env.extend(name, value), locals }
    }

    fn ty_of(&self, x: &str) -> Option<Rc<V>> {
        self.locals.iter().rev().find(|(n, _)| n == x).map(|(_, t)| t.clone())
    }
}

// ----------------------------------------------------------------- kernel

pub struct Kernel<'g> {
    g: &'g Globals,
    goals: RefCell<Vec<(String, Rc<V>)>>,
}

impl<'g> Kernel<'g> {
    pub fn new(g: &'g Globals) -> Kernel<'g> {
        Kernel { g, goals: RefCell::new(Vec::new()) }
    }

    pub fn take_goals(&self) -> Vec<(String, Rc<V>)> {
        self.goals.borrow().clone()
    }

    /// Build an error message, appending the local typing context
    /// (the bindings currently in scope) when there are any.
    fn fail(&self, c: &Ctx, msg: String) -> String {
        if c.locals.is_empty() {
            return msg;
        }
        let mut s = msg;
        s.push_str("\n    context:");
        for (name, ty) in &c.locals {
            s.push_str(&format!("\n        {} : {}", name, self.disp(ty)));
        }
        s
    }

    // ---- evaluation ----------------------------------------------------

    pub fn eval(&self, env: &Env, t: &Term) -> Rc<V> {
        match t {
            Term::Type => Rc::new(V::Type),

            Term::Var(x) => {
                if let Some(v) = env.lookup(x) {
                    v
                } else if let Some(g) = self.g.get(x) {
                    match &g.value {
                        // Definitions are delta-unfolded during evaluation.
                        Some(v) => v.clone(),
                        None => Rc::new(V::Neutral { head: x.clone(), args: Vec::new() }),
                    }
                } else {
                    // Rigid local variable (or typo — the checker catches it).
                    Rc::new(V::Neutral { head: x.clone(), args: Vec::new() })
                }
            }

            Term::Hole(x) => {
                Rc::new(V::Neutral { head: format!("?{}", x), args: Vec::new() })
            }

            Term::App(f, a) => {
                // Strict: evaluate operator and operand, then apply.
                let fv = self.eval(env, f);
                let av = self.eval(env, a);
                self.apply(fv, av)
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
                        args: Vec::new(),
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
                        args: Vec::new(),
                    }),
                },
                cod: Rc::new((**body).clone()),
                env: env.clone(),
            }),

            Term::Eq(a, b) => Rc::new(V::Eq(self.eval(env, a), self.eval(env, b))),

            // Type ascription is transparent.
            Term::Ascribe(t, _) => self.eval(env, t),

            Term::Pair { fst, fst_annot: _, snd } => {
                Rc::new(V::Pair(self.eval(env, fst), self.eval(env, snd)))
            }
        }
    }

    /// Apply a value to an (already evaluated) argument.
    fn apply(&self, f: Rc<V>, a: Rc<V>) -> Rc<V> {
        match &*f {
            // 1. beta.
            V::Lam { binder, body, env } => self.eval(&env.extend(binder, a), body),

            V::Neutral { head, args } => {
                let mut args = args.clone();
                args.push(a);
                let rules = match self.g.get(head) {
                    Some(gl) if !gl.rules.is_empty() => &gl.rules,
                    _ => {
                        return Rc::new(V::Neutral { head: head.clone(), args });
                    }
                };
                // 2. rewrite rules, in declaration order; first match wins.
                for rule in rules {
                    let mut binds = Vec::new();
                    if rule.patterns.len() <= args.len()
                        && rule
                            .patterns
                            .iter()
                            .zip(&args)
                            .all(|(p, v)| self.match_pat(p, v, &mut binds))
                    {
                        let mut res = self.eval(&Env::from_binds(binds), &rule.rhs);
                        // Over-application: the rhs is applied to the rest.
                        for extra in &args[rule.patterns.len()..] {
                            res = self.apply(res, extra.clone());
                        }
                        return res;
                    }
                }
                // 3. stuck.
                Rc::new(V::Neutral { head: head.clone(), args })
            }

            // Applying a non-function is stuck; the typechecker rejects it.
            _ => f,
        }
    }

    // ---- rule matching ---------------------------------------------------

    /// Match a pattern against an evaluated argument. Holes bind; every
    /// other form is a constant that must match exactly. Returns whether
    /// the match succeeded, accumulating hole bindings.
    fn match_pat(&self, pat: &Term, val: &Rc<V>, binds: &mut Vec<(String, Rc<V>)>) -> bool {
        match pat {
            Term::Hole(n) => self.bind_hole(n, val, binds),

            Term::Var(x) => match &**val {
                V::Neutral { head, args } => head == x && args.is_empty(),
                _ => false,
            },

            Term::Type => matches!(&**val, V::Type),

            Term::Ascribe(t, _) => self.match_pat(t, val, binds),

            Term::App(..) => {
                let (head, pargs) = flatten_spine(pat);
                match (head, &**val) {
                    (Term::Var(h), V::Neutral { head: vh, args }) if h == vh => {
                        pargs.len() == args.len()
                            && pargs.iter().zip(args).all(|(p, v)| self.match_pat(p, v, binds))
                    }
                    // `?f x1 .. xn`: the hole matches the whole spine.
                    (Term::Hole(n), _) => self.bind_hole(n, val, binds),
                    _ => false,
                }
            }

            Term::Eq(a, b) => match &**val {
                V::Eq(x, y) => self.match_pat(a, x, binds) && self.match_pat(b, y, binds),
                _ => false,
            },

            Term::Pair { fst, snd, .. } => match &**val {
                V::Pair(x, y) => self.match_pat(fst, x, binds) && self.match_pat(snd, y, binds),
                _ => false,
            },

            // Binder patterns are not part of the pattern language.
            _ => false,
        }
    }

    /// Bind a hole, enforcing that same-named holes get convertible terms.
    fn bind_hole(&self, n: &str, val: &Rc<V>, binds: &mut Vec<(String, Rc<V>)>) -> bool {
        if let Some((_, bound)) = binds.iter().rev().find(|(m, _)| m == n) {
            return self.conv(bound, val);
        }
        binds.push((n.to_owned(), val.clone()));
        true
    }

    // ---- quoting / conversion --------------------------------------------

    /// Read a value back into a term. `display` keeps the original binder
    /// names (uniquified); comparison mode uses depth-unique names so that
    /// plain structural equality is alpha-equality.
    fn quote(&self, v: &V, scope: &mut Vec<(String, String)>, display: bool) -> Term {
        match v {
            V::Type => Term::Type,

            V::Pi { binder, dom, cod, env, .. } => {
                let dom_t = self.quote(dom, scope, display);
                let name = fresh_name(scope, binder, display);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), args: Vec::new() });
                let cod_t = self.quote(&self.eval(&env.extend(binder, rigid), cod), scope, display);
                scope.pop();
                if occurs(&name, &cod_t) {
                    Term::Forall {
                        binder: name,
                        annot: Some(Box::new(dom_t)),
                        body: Box::new(cod_t),
                    }
                } else {
                    // A non-dependent forall is an arrow; normalizing here
                    // makes `A -> B` and `forall _ : A. B` convertible.
                    Term::Arrow(Box::new(dom_t), Box::new(cod_t))
                }
            }

            V::Sigma { binder, dom, cod, env } => {
                let dom_t = self.quote(dom, scope, display);
                let name = fresh_name(scope, binder, display);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), args: Vec::new() });
                let cod_t = self.quote(&self.eval(&env.extend(binder, rigid), cod), scope, display);
                scope.pop();
                // There is no non-dependent pair-type form in the syntax, so
                // a Sigma always quotes as an exists, even when the binder
                // is unused.
                Term::Exists {
                    binder: name,
                    annot: Some(Box::new(dom_t)),
                    body: Box::new(cod_t),
                }
            }

            V::Eq(a, b) => Term::Eq(
                Box::new(self.quote(a, scope, display)),
                Box::new(self.quote(b, scope, display)),
            ),

            V::Lam { binder, body, env } => {
                let name = fresh_name(scope, binder, display);
                scope.push((binder.clone(), name.clone()));
                let rigid = Rc::new(V::Neutral { head: binder.clone(), args: Vec::new() });
                let body_t = self.quote(&self.eval(&env.extend(binder, rigid), body), scope, display);
                scope.pop();
                // Eta-reduce in comparison mode: `\x. f x` is the same value
                // as `f` when the fresh binder occurs exactly once, as the
                // direct argument. Display mode keeps the lambda visible.
                if !display {
                    if let Term::App(f, a) = &body_t {
                        if let Term::Var(x) = &**a {
                            if *x == name && !occurs(&name, f) {
                                return (**f).clone();
                            }
                        }
                    }
                }
                Term::Lambda { binder: name, annot: None, body: Box::new(body_t) }
            }

            V::Pair(a, b) => Term::Pair {
                fst: Box::new(self.quote(a, scope, display)),
                fst_annot: None,
                snd: Box::new(self.quote(b, scope, display)),
            },

            V::Neutral { head, args } => {
                let name = scope
                    .iter()
                    .rev()
                    .find(|(o, _)| o == head)
                    .map(|(_, p)| p.clone())
                    .unwrap_or_else(|| head.clone());
                let base = match head.strip_prefix('?') {
                    Some(hole) => Term::Hole(hole.to_owned()),
                    None => Term::Var(name),
                };
                args.iter()
                    .fold(base, |f, a| Term::App(Box::new(f), Box::new(self.quote(a, scope, display))))
            }
        }
    }

    /// Conversion: normal forms compared up to alpha.
    pub fn conv(&self, a: &Rc<V>, b: &Rc<V>) -> bool {
        let mut scope = Vec::new();
        self.quote(a, &mut scope, false) == self.quote(b, &mut scope, false)
    }

    /// Pretty-print a value (fully evaluated, definitions unfolded).
    pub fn disp(&self, v: &V) -> String {
        self.quote(v, &mut Vec::new(), true).to_string()
    }

    /// Normal form of an evaluated value, pretty-printed.
    pub fn nf(&self, v: &Rc<V>) -> String {
        self.disp(v)
    }

    // ---- bidirectional checking -------------------------------------------

    pub fn infer(&self, c: &Ctx, t: &Term) -> R<Rc<V>> {
        match t {
            Term::Type => Ok(Rc::new(V::Type)),

            Term::Var(x) => c
                .ty_of(x)
                .or_else(|| self.g.get(x).map(|g| g.ty.clone()))
                .ok_or_else(|| self.fail(c, format!("unknown variable `{}`", x))),

            Term::Hole(x) => Err(self.fail(c, format!(
                "cannot infer a type for hole `?{}`; holes are only allowed where a type is expected",
                x
            ))),

            Term::App(f, a) => {
                let ft = self.infer(c, f)?;
                match &*ft {
                    V::Pi { binder, dom, cod, env, .. } => {
                        self.check(c, a, dom)?;
                        let av = self.eval(&c.env, a);
                        Ok(self.eval(&env.extend(binder, av), cod))
                    }
                    other => Err(self.fail(c, format!(
                        "cannot apply a non-function of type `{}`",
                        self.disp(other)
                    ))),
                }
            }

            Term::Arrow(a, b) => {
                self.check(c, a, &Rc::new(V::Type))?;
                self.check(c, b, &Rc::new(V::Type))?;
                Ok(Rc::new(V::Type))
            }

            Term::Forall { binder, annot, body } => {
                let ann = annot
                    .as_ref()
                    .ok_or_else(|| self.fail(c, format!("cannot infer `forall {}` without an annotation", binder)))?;
                self.check(c, ann, &Rc::new(V::Type))?;
                let dom = self.eval(&c.env, ann);
                self.check(&c.rigid(binder, dom), body, &Rc::new(V::Type))?;
                Ok(Rc::new(V::Type))
            }

            Term::Exists { binder, annot, body } => {
                let ann = annot
                    .as_ref()
                    .ok_or_else(|| self.fail(c, format!("cannot infer `exists {}` without an annotation", binder)))?;
                self.check(c, ann, &Rc::new(V::Type))?;
                let dom = self.eval(&c.env, ann);
                self.check(&c.rigid(binder, dom), body, &Rc::new(V::Type))?;
                Ok(Rc::new(V::Type))
            }

            Term::Eq(a, b) => {
                let ta = self.infer(c, a)?;
                self.check(c, b, &ta)?;
                Ok(Rc::new(V::Type))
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
                let c2 = self.elab_let(c, binder, annot, value)?;
                self.infer(&c2, body)
            }

            Term::Ascribe(t, ann) => {
                self.check(c, ann, &Rc::new(V::Type))?;
                let tv = self.eval(&c.env, ann);
                self.check(c, t, &tv)?;
                Ok(tv)
            }
        }
    }

    pub fn check(&self, c: &Ctx, t: &Term, ty: &Rc<V>) -> R<()> {
        match t {
            Term::Lambda { binder, annot, body } => match &**ty {
                V::Pi { dom, cod, env, .. } => {
                    if let Some(ann) = annot {
                        self.check(c, ann, &Rc::new(V::Type))?;
                        let annv = self.eval(&c.env, ann);
                        if !self.conv(&annv, dom) {
                            return Err(self.fail(c, format!(
                                "lambda annotation `{}` does not match expected domain `{}`",
                                self.disp(&annv),
                                self.disp(dom)
                            )));
                        }
                    }
                    let rigid = Rc::new(V::Neutral { head: binder.clone(), args: Vec::new() });
                    let codv = self.eval(&env.extend(binder, rigid), cod);
                    self.check(&c.rigid(binder, dom.clone()), body, &codv)
                }
                other => Err(self.fail(
                    c,
                    format!("expected `{}`, but found a lambda", self.disp(other))
                )),
            },

            // A hole is a goal: it checks against anything and is recorded.
            Term::Hole(n) => {
                self.goals.borrow_mut().push((n.clone(), ty.clone()));
                Ok(())
            }

            Term::Let { binder, annot, value, body } => {
                let c2 = self.elab_let(c, binder, annot, value)?;
                self.check(&c2, body, ty)
            }

            Term::Pair { fst, fst_annot, snd } => match &**ty {
                V::Sigma { binder, dom, cod, env } => {
                    if let Some(ann) = fst_annot {
                        self.check(c, ann, &Rc::new(V::Type))?;
                        let annv = self.eval(&c.env, ann);
                        if !self.conv(&annv, dom) {
                            return Err(self.fail(c, format!(
                                "pair annotation `{}` does not match expected domain `{}`",
                                self.disp(&annv),
                                self.disp(dom)
                            )));
                        }
                    }
                    self.check(c, fst, dom)?;
                    let fstv = self.eval(&c.env, fst);
                    let codv = self.eval(&env.extend(binder, fstv), cod);
                    self.check(c, snd, &codv)
                }
                other => Err(self.fail(
                    c,
                    format!("expected `{}`, but found a pair", self.disp(other))
                )),
            },

            Term::Ascribe(t2, ann) => {
                self.check(c, ann, &Rc::new(V::Type))?;
                let tv = self.eval(&c.env, ann);
                self.check(c, t2, &tv)?;
                if self.conv(&tv, ty) {
                    Ok(())
                } else {
                    Err(self.fail(c, format!(
                        "ascription `{}` does not match expected type `{}`",
                        self.disp(&tv),
                        self.disp(ty)
                    )))
                }
            }

            _ => {
                let it = self.infer(c, t)?;
                if self.conv(&it, ty) {
                    Ok(())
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

    fn elab_let(&self, c: &Ctx, binder: &str, annot: &Option<Box<Term>>, value: &Term) -> R<Ctx> {
        match annot {
            Some(ann) => {
                self.check(c, ann, &Rc::new(V::Type))?;
                let tv = self.eval(&c.env, ann);
                self.check(c, value, &tv)?;
                Ok(c.defined(binder, tv, self.eval(&c.env, value)))
            }
            None => {
                let tv = self.infer(c, value)?;
                Ok(c.defined(binder, tv, self.eval(&c.env, value)))
            }
        }
    }
}

// ------------------------------------------------------------- elaboration

/// Check one statement against the current globals and (for axioms and
/// definitions) extend them. Returns a human-readable summary.
pub fn elaborate(
    g: &mut Globals,
    stmt: Stmt,
    goals: &mut Vec<(String, Rc<V>)>,
) -> R<String> {
    match stmt {
        Stmt::Axiom { name, ty } => {
            let tyv = {
                let k = Kernel::new(g);
                k.check(&Ctx::new(), &ty, &Rc::new(V::Type))?;
                let tyv = k.eval(&Env::default(), &ty);
                goals.extend(k.take_goals());
                tyv
            };
            g.insert(Global { name: name.clone(), ty: tyv, value: None, rules: Vec::new() })?;
            Ok(format!("axiom {} : {}", name, ty))
        }

        Stmt::Definition { name, ty, value } => {
            let (tyv, vv) = {
                let k = Kernel::new(g);
                k.check(&Ctx::new(), &ty, &Rc::new(V::Type))?;
                let tyv = k.eval(&Env::default(), &ty);
                k.check(&Ctx::new(), &value, &tyv)?;
                let vv = k.eval(&Env::default(), &value);
                goals.extend(k.take_goals());
                (tyv, vv)
            };
            g.insert(Global { name: name.clone(), ty: tyv, value: Some(vv), rules: Vec::new() })?;
            Ok(format!("let {} : {}", name, ty))
        }

        Stmt::Rule { name, patterns, rhs } => {
            g.add_rule(&name, Rule { patterns: patterns.clone(), rhs: rhs.clone() })?;
            Ok(format!(
                "rule {} {} := {}",
                name,
                patterns.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(" "),
                rhs
            ))
        }

        Stmt::Eval { term } => {
            let k = Kernel::new(g);
            // The term must be well-typed before it is evaluated.
            let ty = k.infer(&Ctx::new(), &term)?;
            // Fully evaluate: delta-unfold definitions, beta, fire rules,
            // and reduce under binders.
            let v = k.eval(&Env::default(), &term);
            Ok(format!("eval {} : {}  ≡  {}", term, k.disp(&ty), k.nf(&v)))
        }

        Stmt::Check { term, ty } => {
            let k = Kernel::new(g);
            let tyv = k.eval(&Env::default(), &ty);
            k.check(&Ctx::new(), &term, &tyv)?;
            Ok(format!("check {} : {}", term, ty))
        }
    }
}

// ---------------------------------------------------------------- helpers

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

/// Does `name` occur free in `t`?
fn occurs(name: &str, t: &Term) -> bool {
    match t {
        Term::Var(x) => x == name,
        Term::Type | Term::Hole(_) => false,
        Term::App(f, a) | Term::Eq(f, a) | Term::Arrow(f, a) => {
            occurs(name, f) || occurs(name, a)
        }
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

/// A fresh printable name for a binder. Comparison mode embeds the scope
/// depth (`x#3`), which cannot collide with any identifier, so structural
/// equality of quoted terms is exactly alpha-equality.
fn fresh_name(scope: &[(String, String)], binder: &str, display: bool) -> String {
    if display {
        let mut name = binder.to_owned();
        while scope.iter().any(|(_, p)| *p == name) {
            name.push('\'');
        }
        name
    } else {
        // Depth-only canonical name: independent of the binder's spelling, so
        // structural equality of quoted terms is exactly alpha-equality.
        // (`n#3` keyed on the binder name would make `\n. f n` and `\x. f x`
        // compare unequal.) The leading `#` cannot collide with any
        // identifier, which the occurrence check below relies on.
        format!("#{}", scope.len())
    }
}
