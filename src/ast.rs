//! Abstract syntax for tt, mirroring tt.grammar.

#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Axiom { name: String, ty: Term },
    /// `rule head p1 .. pn := rhs;` — a computation rule for `head`.
    /// The grammar writes the LHS as `Ident Term`; we parse the pattern
    /// arguments as a spine of atoms so the head stays applied to them
    /// (`rule rec ?A ?z ?s zero` is head `rec`, patterns `[?A, ?z, ?s, zero]`,
    /// not the mis-nested `((?A ?z) ?s) zero`).
    /// Within a pattern, holes (`?x`) bind; identifiers and every other form
    /// are constants that must match exactly.
    Rule { name: String, patterns: Vec<Term>, rhs: Term },
    Definition { name: String, ty: Term, value: Term },
}

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Type,
    Var(String),
    /// `f a` — application, left-associative, tightest-binding.
    App(Box<Term>, Box<Term>),
    /// `a = b` — non-associative.
    Eq(Box<Term>, Box<Term>),
    /// `a -> b` — right-associative.
    Arrow(Box<Term>, Box<Term>),
    /// `a : b` — right-associative, loosest-binding.
    Ascribe(Box<Term>, Box<Term>),
    /// `\ x (: T)?. body`
    Lambda { binder: String, annot: Option<Box<Term>>, body: Box<Term> },
    /// `let x (: T)? := v in b`
    Let { binder: String, annot: Option<Box<Term>>, value: Box<Term>, body: Box<Term> },
    /// `forall x (: T)?. body`
    Forall { binder: String, annot: Option<Box<Term>>, body: Box<Term> },
    /// `exists x (: T)?. body`
    Exists { binder: String, annot: Option<Box<Term>>, body: Box<Term> },
    /// `[ a (: T)?, b ]`
    Pair { fst: Box<Term>, fst_annot: Option<Box<Term>>, snd: Box<Term> },
    /// `?name` — a named goal. In proof terms these are unfinished goals; in
    /// a rule LHS pattern, a hole binds and every other subterm is a constant
    /// that must match exactly.
    Hole(String),
}

impl Stmt {
    pub fn name(&self) -> &str {
        match self {
            Stmt::Axiom { name, .. }
            | Stmt::Rule { name, .. }
            | Stmt::Definition { name, .. } => name,
        }
    }
}
