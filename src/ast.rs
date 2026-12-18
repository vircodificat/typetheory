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
    /// `eval term;` — fully evaluate the term and print it.
    Eval { term: Term },
    /// `check term : ty;` — typecheck the term against the annotated type.
    Check { term: Term, ty: Term },
    Definition { name: String, ty: Term, value: Term },
    Panic,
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
    Sys(Vec<(Term, Term)>),
    Endpoint(bool),
    FaceAnd(Box<Term>, Box<Term>),
    FaceOr(Box<Term>, Box<Term>),
    /// `?name` — a named goal. In proof terms these are unfinished goals; in
    /// a rule LHS pattern, a hole binds and every other subterm is a constant
    /// that must match exactly.
    Hole(String),
    /// Path application with recorded endpoints. Produced only by
    /// elaboration (never by the parser). Printed as `path arg`.
    PApp { path: Box<Term>, arg: Box<Term>, left: Box<Term>, right: Box<Term> },
}

// ---------------------------------------------------------------- printing

use std::fmt;

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&show(self, 0))
    }
}

/// Binding power, tightest to loosest: atoms > application > `=` > `/\`
/// > `\/` > `->` > `:` > binders/pairs. `show(t, min)` parenthesizes `t`
/// when its binding power is below `min`, so output re-parses to the same
/// term.
fn show(t: &Term, min: u8) -> String {
    let prec = |t: &Term| match t {
        Term::Var(_) | Term::Hole(_) | Term::Type | Term::Sys(_) | Term::Endpoint(_) => 7,
        Term::App(..) | Term::PApp { .. } => 6,
        Term::Eq(..) => 5,
        Term::FaceAnd(..) => 4,
        Term::FaceOr(..) => 3,
        Term::Arrow(..) => 2,
        Term::Ascribe(..) => 1,
        Term::Lambda { .. }
        | Term::Let { .. }
        | Term::Forall { .. }
        | Term::Exists { .. }
        | Term::Pair { .. } => 0,
    };
    let s = match t {
        Term::Var(x) => x.clone(),
        Term::Hole(x) => format!("?{}", x),
        Term::Type => "Type".to_string(),
        Term::Endpoint(b) => (if *b { "1" } else { "0" }).to_string(),
        Term::App(f, a) => format!("{} {}", show(f, 6), show(a, 7)),
        Term::PApp { path, arg, .. } => {
            format!("{} {}", show(path, 6), show(arg, 7))
        }
        Term::Eq(a, b) => format!("{} = {}", show(a, 6), show(b, 6)),
        Term::FaceAnd(a, b) => format!("{} /\\ {}", show(a, 5), show(b, 4)),
        Term::FaceOr(a, b) => format!("{} \\/ {}", show(a, 4), show(b, 3)),
        Term::Arrow(a, b) => format!("{} -> {}", show(a, 3), show(b, 2)),
        Term::Ascribe(t, ty) => format!("{} : {}", show(t, 6), show(ty, 6)),
        Term::Lambda { binder, annot, body } => {
            format!("\\ {}{} . {}", binder, annot_str(annot), show(body, 0))
        }
        Term::Let { binder, annot, value, body } => format!(
            "let {}{} := {} in {}",
            binder,
            annot_str(annot),
            show(value, 0),
            show(body, 0)
        ),
        Term::Forall { binder, annot, body } => {
            format!("forall {}{} . {}", binder, annot_str(annot), show(body, 0))
        }
        Term::Exists { binder, annot, body } => {
            format!("exists {}{} . {}", binder, annot_str(annot), show(body, 0))
        }
        Term::Sys(bs) if bs.is_empty() => "[]".to_string(),
        Term::Sys(bs) => format!(
            "[ {} ]",
            bs.iter()
                .map(|(f, b)| format!("{} |-> {}", show(f, 2), show(b, 2)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::Pair { fst, fst_annot, snd } => format!(
            "[ {}{}, {} ]",
            show(fst, 0),
            annot_str(fst_annot),
            show(snd, 0)
        ),
    };
    if prec(t) < min {
        format!("({})", s)
    } else {
        s
    }
}

fn annot_str(annot: &Option<Box<Term>>) -> String {
    match annot {
        Some(t) => format!(" : {}", show(t, 0)),
        None => String::new(),
    }
}

impl Stmt {
    pub fn name(&self) -> &str {
        match self {
            Stmt::Axiom { name, .. }
            | Stmt::Rule { name, .. }
            | Stmt::Definition { name, .. } => name,
            // An eval, check, or panic has no declared name.
            Stmt::Eval { .. } | Stmt::Check { .. } | Stmt::Panic => "",
        }
    }
}
