use std::rc::Rc;

use crate::check::{Ctx, Env, Global, Globals, Kernel, V};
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
    Builtin { name: "i0", ty: "I", arity: 0, reduce: Some(b_i0), side: None },
    Builtin { name: "i1", ty: "I", arity: 0, reduce: Some(b_i1), side: None },
    Builtin { name: "neg", ty: "I -> I", arity: 1, reduce: Some(b_neg), side: None },
    Builtin { name: "min", ty: "I -> I -> I", arity: 2, reduce: Some(b_min), side: None },
    Builtin { name: "max", ty: "I -> I -> I", arity: 2, reduce: Some(b_max), side: None },
    Builtin {
        name: "when",
        ty: "I -> SSet",
        arity: 1,
        reduce: Some(b_when),
        side: None,
    },
    Builtin { name: "always", ty: "when i1", arity: 0, reduce: None, side: None },
    Builtin {
        name: "or",
        ty: "forall phi : I. forall psi : I. forall A : when (max phi psi) -> Type. \
             (forall o : when phi. A always) -> (forall o : when psi. A always) \
             -> forall o : when (max phi psi). A o",
        arity: 6,
        reduce: Some(b_or),
        side: Some((5, side_or)),
    },
    Builtin {
        name: "never",
        ty: "forall A : when i0 -> Type. forall o : when i0. A o",
        arity: 2,
        reduce: None,
        side: None,
    },
    Builtin {
        name: "PathP",
        ty: "forall A : I -> Type. A i0 -> A i1 -> Type",
        arity: 3,
        reduce: Some(b_pathp),
        side: None,
    },
    Builtin {
        name: "transp",
        ty: "forall A : I -> Type. forall phi : I. A i0 -> A i1",
        arity: 3,
        reduce: Some(kan::b_transp),
        side: Some((2, kan::side_transp)),
    },
    Builtin {
        name: "hcomp",
        ty: "forall A : Type. forall phi : I. (I -> when phi -> A) -> A -> A",
        arity: 4,
        reduce: Some(kan::b_hcomp),
        side: Some((4, kan::side_hcomp)),
    },
    Builtin {
        name: "hfill",
        ty: "forall A : Type. forall phi : I. (I -> when phi -> A) -> A -> I -> A",
        arity: 5,
        reduce: Some(kan::b_hfill),
        side: Some((4, kan::side_hfill)),
    },
    Builtin {
        name: "comp",
        ty: "forall A : I -> Type. forall phi : I. \
             (forall i : I. when phi -> A i) -> A i0 -> A i1",
        arity: 4,
        reduce: Some(kan::b_comp),
        side: Some((4, kan::side_comp)),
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

pub fn install() -> Globals {
    let mut g = Globals::default();
    for b in BUILTINS {
        let ty = if b.name == "IUniv" || b.name == "SSet" {
            Rc::new(V::SSet)
        } else {
            let term = crate::tt::TermParser::new()
                .parse(crate::lexer::Lexer::new(b.ty))
                .unwrap_or_else(|e| panic!("builtin `{}` type does not parse: {e}", b.name));
            let k = Kernel::new(&g);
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
    g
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

fn b_i0(_k: &Kernel, _args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::Formula(Formula::zero())))
}

fn b_i1(_k: &Kernel, _args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::Formula(Formula::one())))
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

fn b_when(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::When(args[0].clone())))
}

fn always_value() -> Rc<V> {
    Rc::new(V::Neutral { head: "always".to_string(), spine: Vec::new() })
}

fn b_or(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let phi = ival(k, &args[0])?;
    if phi.is_one() {
        return Some(k.apply(args[3].clone(), always_value()));
    }
    let psi = ival(k, &args[1])?;
    if psi.is_one() {
        return Some(k.apply(args[4].clone(), always_value()));
    }
    None
}

fn side_or(k: &Kernel, c: &Ctx, args: &[Rc<V>]) -> Result<(), String> {
    let phi = ival(k, &args[0])
        .ok_or_else(|| "`or` face arguments must be intervals".to_string())?;
    let psi = ival(k, &args[1])
        .ok_or_else(|| "`or` face arguments must be intervals".to_string())?;
    let alw = always_value();
    let u = k.apply(args[3].clone(), alw.clone());
    let v = k.apply(args[4].clone(), alw);
    let c2 = c.assume(Rc::new(V::Formula(phi.min(&psi))));
    if k.conv_ctx(&c2, &u, &v) {
        Ok(())
    } else {
        Err(format!(
            "`or` branches disagree on `min {} {}`: `{}` vs `{}`",
            paren(k.disp(&args[0])),
            paren(k.disp(&args[1])),
            k.disp(&u),
            k.disp(&v)
        ))
    }
}

fn paren(s: String) -> String {
    if s.contains(' ') {
        format!("({})", s)
    } else {
        s
    }
}

fn b_pathp(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(Rc::new(V::PathP {
        line: args[0].clone(),
        left: args[1].clone(),
        right: args[2].clone(),
    }))
}

fn b_first(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    match &*args[2] {
        V::Pair(x, _) => Some(x.clone()),
        _ => None,
    }
}

fn b_second(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    match &*args[2] {
        V::Pair(_, y) => Some(y.clone()),
        _ => None,
    }
}
