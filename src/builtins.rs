use std::rc::Rc;

use crate::check::{Ctx, Env, Global, Globals, Kernel, V};
use crate::glue;
use crate::kan;
use crate::interval::Formula;

pub struct Builtin {
    pub name: &'static str,
    pub ty: &'static str,
    pub arity: usize,
    pub reduce: Option<fn(&Kernel, &[Rc<V>]) -> Option<Rc<V>>>,
    pub side: Option<(usize, fn(&Kernel, &Ctx, &[Rc<V>]) -> Result<(), String>)>,
}

pub static BUILTINS: &[Builtin] = &[
    Builtin {
        name: "IUniv",
        ty: "SSet",
        arity: 0,
        reduce: Some(b_iuniv),
        side: None,
    },
    Builtin {
        name: "SSet",
        ty: "SSet",
        arity: 0,
        reduce: Some(b_sset),
        side: None,
    },
    Builtin { name: "I", ty: "IUniv", arity: 0, reduce: None, side: None },

    Builtin { name: "neg", ty: "I -> I", arity: 1, reduce: Some(b_neg), side: None },
    Builtin { name: "min", ty: "I -> I -> I", arity: 2, reduce: Some(b_min), side: None },
    Builtin { name: "max", ty: "I -> I -> I", arity: 2, reduce: Some(b_max), side: None },
    Builtin {
        name: "PathP",
        ty: "forall A : I -> Type. A 0 -> A 1 -> Type",
        arity: 3,
        reduce: Some(b_pathp),
        side: None,
    },
    Builtin {
        name: "transp",
        ty: "forall A : I -> Type. forall phi : I. A 0 -> A 1",
        arity: 3,
        reduce: Some(kan::b_transp),
        side: Some((2, kan::side_transp)),
    },
    Builtin {
        name: "hcomp",
        ty: "forall A : Type. forall phi : I. (I -> A) -> A -> A",
        arity: 4,
        reduce: Some(kan::b_hcomp),
        side: None,
    },
    Builtin {
        name: "first",
        ty: "forall A : Type. forall P : A -> Type. (exists a : A. P a) -> A",
        arity: 3,
        reduce: Some(b_first),
        side: None,
    },
    Builtin {
        name: "second",
        ty: "forall A : Type. forall P : A -> Type. forall p : (exists a : A. P a). P (first A P p)",
        arity: 3,
        reduce: Some(b_second),
        side: None,
    },
];

pub static GLUE_BUILTINS: &[Builtin] = &[
    Builtin {
        name: "Glue",
        ty: "forall A : Type. forall phi : I. (exists T : Type. exists f : T -> A. forall y : A. exists c : (exists x : T. f x = y). forall z : (exists x : T. f x = y). c = z) -> Type",
        arity: 3,
        reduce: Some(glue::b_glue_type),
        side: None,
    },
    Builtin {
        name: "glue",
        ty: "forall A : Type. forall phi : I. forall Te : (exists T : Type. exists f : T -> A. forall y : A. exists c : (exists x : T. f x = y). forall z : (exists x : T. f x = y). c = z). \
             first Type (\\T. exists f : T -> A. forall y : A. exists c : (exists x : T. f x = y). forall z : (exists x : T. f x = y). c = z) Te -> A -> Glue A phi Te",
        arity: 5,
        reduce: Some(glue::b_glue),
        side: None,
    },
    Builtin {
        name: "unglue",
        ty: "forall A : Type. forall phi : I. forall Te : (exists T : Type. exists f : T -> A. forall y : A. exists c : (exists x : T. f x = y). forall z : (exists x : T. f x = y). c = z). \
             Glue A phi Te -> A",
        arity: 4,
        reduce: Some(glue::b_unglue),
        side: None,
    },
];

pub fn install() -> Globals {
    let mut g = Globals::default();
    install_table(&mut g, BUILTINS, false);
    install_table(&mut g, GLUE_BUILTINS, true);
    g
}

fn install_table(g: &mut Globals, table: &'static [Builtin], raw: bool) {
    for b in table {
        let ty = if b.name == "IUniv" || b.name == "SSet" {
            Rc::new(V::SSet)
        } else {
            let term = crate::tt::TermParser::new()
                .parse(crate::lexer::Lexer::new(b.ty))
                .unwrap_or_else(|e| panic!("builtin `{}` type does not parse: {e}", b.name));
            let k = if raw { Kernel::new_raw(g) } else { Kernel::new(g) };
            let (term, _) = k
                .infer_type(&Ctx::new(), &term)
                .unwrap_or_else(|e| panic!("builtin `{}` type error: {e}", b.name));
            k.eval(&Env::default(), &term)
        };
        g.insert(Global {
            name: b.name.to_string(),
            ty,
            value: None,
            rules: Vec::new(),
            builtin: Some(b),
        })
        .unwrap_or_else(|e| panic!("{e}"));
    }
}

fn ival(k: &Kernel, v: &Rc<V>) -> Option<Formula> {
    match &**v {
        V::Formula(f) => Some(f.clone()),
        V::Neutral { .. } => Some(Formula::atom(k, v.clone())),
        _ => None,
    }
}

fn b_iuniv(_k: &Kernel, _args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::IUniv))
}

fn b_sset(_k: &Kernel, _args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::SSet))
}

fn b_neg(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let f = ival(k, &args[0])?;
    Some(Rc::new(V::Formula(f.neg())))
}

fn b_min(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let a = ival(k, &args[0])?;
    let b = ival(k, &args[1])?;
    Some(Rc::new(V::Formula(a.min(&b))))
}

fn b_max(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let a = ival(k, &args[0])?;
    let b = ival(k, &args[1])?;
    Some(Rc::new(V::Formula(a.max(&b))))
}

fn b_pathp(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::PathP {
        line: args[0].clone(),
        left: args[1].clone(),
        right: args[2].clone(),
    }))
}

fn b_first(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    match &*args[2] {
        V::Pair(x, _) => Some(x.clone()),
        V::Sys(bs) => Some(k.sys(
            bs.iter()
                .map(|(f, w)| (f.clone(), kan::first_v(k, &args[0], &args[1], w)))
                .collect(),
        )),
        _ => None,
    }
}

fn b_second(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    match &*args[2] {
        V::Pair(_, y) => Some(y.clone()),
        V::Sys(bs) => Some(k.sys(
            bs.iter()
                .map(|(f, w)| (f.clone(), kan::second_v(k, &args[0], &args[1], w)))
                .collect(),
        )),
        _ => None,
    }
}
