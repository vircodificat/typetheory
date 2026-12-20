use std::rc::Rc;

use crate::ast::Term;
use crate::check::{Ctx, Elim, Env, Kernel, V};
use crate::kan::{
    abs, app_chain, is_zero, comp_v, first_v, fmax, fneg, fmin, fone, fzero, hcomp_v, hfill_v, ival,
    is_one, papp_v, rebind, second_v, sys_map, sys_v, transp_v, Rigid,
};

pub(crate) fn spine_args(v: &V, head: &str, n: usize) -> Option<Vec<Rc<V>>> {
    match v {
        V::Neutral { head: h, spine } if h == head && spine.len() == n => spine
            .iter()
            .map(|e| match e {
                Elim::App(a) => Some(a.clone()),
                Elim::PApp { .. } => None,
            })
            .collect(),
        _ => None,
    }
}

pub(crate) fn glue_args(v: &V) -> Option<(Rc<V>, Rc<V>, Rc<V>)> {
    let a = spine_args(v, "Glue", 3)?;
    Some((a[0].clone(), a[1].clone(), a[2].clone()))
}

fn pi_v(k: &Kernel, hint: &str, dom: &Rc<V>, f: impl Fn(&Rc<V>) -> Rc<V>) -> Rc<V> {
    let fam = abs(k, hint, f);
    let name = k.fresh(hint);
    let cod = Term::App(Box::new(Term::Var("#fam".to_string())), Box::new(Term::Var(name.clone())));
    Rc::new(V::Pi { binder: name, dom: dom.clone(), cod: Rc::new(cod), env: Env::default().extend("#fam", fam) })
}

fn sigma_v(k: &Kernel, hint: &str, dom: &Rc<V>, f: impl Fn(&Rc<V>) -> Rc<V>) -> Rc<V> {
    let fam = abs(k, hint, f);
    let name = k.fresh(hint);
    let cod = Term::App(Box::new(Term::Var("#fam".to_string())), Box::new(Term::Var(name.clone())));
    Rc::new(V::Sigma { binder: name, dom: dom.clone(), cod: Rc::new(cod), env: Env::default().extend("#fam", fam) })
}

fn path_v(k: &Kernel, ty: &Rc<V>, a: &Rc<V>, b: &Rc<V>) -> Rc<V> {
    let ty = ty.clone();
    Rc::new(V::PathP {
        line: abs(k, "_", move |_| ty.clone()),
        left: a.clone(),
        right: b.clone(),
    })
}

fn arrow_v(k: &Kernel, t: &Rc<V>, a: &Rc<V>) -> Rc<V> {
    pi_v(k, "_", t, |_| a.clone())
}

pub(crate) fn fiber_ty(k: &Kernel, t: &Rc<V>, a: &Rc<V>, f: &Rc<V>, y: &Rc<V>) -> Rc<V> {
    sigma_v(k, "x", t, |x| path_v(k, a, &k.apply(f.clone(), x.clone()), y))
}

fn contr_fam(k: &Kernel, c: &Rc<V>) -> Rc<V> {
    abs(k, "c", |c0| pi_v(k, "z", c, |z| path_v(k, c, c0, z)))
}

pub(crate) fn is_contr_ty(k: &Kernel, c: &Rc<V>) -> Rc<V> {
    sigma_v(k, "c", c, |c0| pi_v(k, "z", c, |z| path_v(k, c, c0, z)))
}

pub(crate) fn is_equiv_ty(k: &Kernel, t: &Rc<V>, a: &Rc<V>, f: &Rc<V>) -> Rc<V> {
    pi_v(k, "y", a, |y| is_contr_ty(k, &fiber_ty(k, t, a, f, y)))
}

fn is_equiv_fam(k: &Kernel, t: &Rc<V>, a: &Rc<V>) -> Rc<V> {
    abs(k, "f", |f| is_equiv_ty(k, t, a, f))
}

pub(crate) fn eqs_ty(k: &Kernel, t: &Rc<V>, a: &Rc<V>) -> Rc<V> {
    sigma_v(k, "f", &arrow_v(k, t, a), |f| is_equiv_ty(k, t, a, f))
}

fn eqs_fun(k: &Kernel, t: &Rc<V>, a: &Rc<V>, e: &Rc<V>) -> Rc<V> {
    first_v(k, &arrow_v(k, t, a), &is_equiv_fam(k, t, a), e)
}

fn eqs_proof(k: &Kernel, t: &Rc<V>, a: &Rc<V>, e: &Rc<V>) -> Rc<V> {
    second_v(k, &arrow_v(k, t, a), &is_equiv_fam(k, t, a), e)
}

fn extend_fiber(
    k: &Kernel,
    fib_ty: &Rc<V>,
    contr: &Rc<V>,
    walls: Vec<(Rc<V>, Rc<V>)>,
) -> Rc<V> {
    let fam = contr_fam(k, fib_ty);
    let center = first_v(k, fib_ty, &fam, contr);
    let face = walls.iter().fold(fzero(), |acc, (f, _)| fmax(k, &acc, f));
    let tube = abs(k, "j", |j| {
        let bs = walls
            .iter()
            .map(|(f, z)| {
                let p = k.apply(second_v(k, fib_ty, &fam, contr), z.clone());
                (f.clone(), papp_v(k, &p, j, &center, z))
            })
            .collect();
        sys_v(k, bs)
    });
    hcomp_v(k, fib_ty, &face, &tube, &center)
}

pub(crate) fn id_is_equiv(k: &Kernel, a: &Rc<V>) -> Rc<V> {
    abs(k, "y", |y| {
        let fam = abs(k, "x", |x| path_v(k, a, x, y));
        let yc = y.clone();
        let center = Rc::new(V::Pair(y.clone(), abs(k, "i", move |_| yc.clone())));
        let contr = abs(k, "z", |z| {
            let p = second_v(k, a, &fam, z);
            let z1 = first_v(k, a, &fam, z);
            abs(k, "i", |i| {
                let ni = fneg(k, i);
                let x = papp_v(k, &p, &ni, &z1, y);
                let q = abs(k, "j", |j| papp_v(k, &p, &fmax(k, &ni, j), &z1, y));
                Rc::new(V::Pair(x, q))
            })
        });
        Rc::new(V::Pair(center, contr))
    })
}

pub(crate) fn transp_eqs(k: &Kernel, line: &Rc<V>) -> Rc<V> {
    let l0 = k.apply(line.clone(), fzero());
    let fun = transp_v2(k, line, &fzero());
    let fam = abs(k, "i", |i| {
        let li = k.apply(line.clone(), i.clone());
        let sub = abs(k, "j", |j| k.apply(line.clone(), fmin(k, i, j)));
        is_equiv_ty(k, &l0, &li, &transp_v2(k, &sub, &fneg(k, i)))
    });
    let proof = transp_v(k, &fam, &fzero(), &id_is_equiv(k, &l0));
    Rc::new(V::Pair(fun, proof))
}

fn transp_v2(k: &Kernel, line: &Rc<V>, phi: &Rc<V>) -> Rc<V> {
    app_chain(k, "transp", &[line.clone(), phi.clone()])
}

pub(crate) fn equiv_fam(k: &Kernel, a: &Rc<V>) -> Rc<V> {
    abs(k, "T", |t| eqs_ty(k, t, a))
}

pub(crate) fn glue_sig(k: &Kernel, a: &Rc<V>) -> Rc<V> {
    sigma_v(k, "T", &Rc::new(V::Type), |t| eqs_ty(k, t, a))
}

pub(crate) fn te_t(k: &Kernel, a: &Rc<V>, te: &Rc<V>) -> Rc<V> {
    first_v(k, &Rc::new(V::Type), &equiv_fam(k, a), te)
}

pub(crate) fn te_e(k: &Kernel, a: &Rc<V>, te: &Rc<V>) -> Rc<V> {
    second_v(k, &Rc::new(V::Type), &equiv_fam(k, a), te)
}

pub(crate) fn equiv_fun(k: &Kernel, t: &Rc<V>, a: &Rc<V>, e: &Rc<V>, x: &Rc<V>) -> Rc<V> {
    k.apply(eqs_fun(k, t, a, e), x.clone())
}

fn glue_v(k: &Kernel, a: &Rc<V>, phi: &Rc<V>, te: &Rc<V>, t: &Rc<V>, x: &Rc<V>) -> Rc<V> {
    app_chain(k, "glue", &[a.clone(), phi.clone(), te.clone(), t.clone(), x.clone()])
}

fn unglue_v(k: &Kernel, a: &Rc<V>, phi: &Rc<V>, te: &Rc<V>, g: &Rc<V>) -> Rc<V> {
    app_chain(k, "unglue", &[a.clone(), phi.clone(), te.clone(), g.clone()])
}

pub fn b_glue_type(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    if is_one(&args[1]) {
        return Some(te_t(k, &args[0], &args[2]));
    }
    None
}

pub fn b_glue(_k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    if is_one(&args[1]) {
        return Some(args[3].clone());
    }
    None
}

pub fn b_unglue(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let (a, phi, te, g) = (&args[0], &args[1], &args[2], &args[3]);
    if is_one(phi) {
        return Some(equiv_fun(k, &te_t(k, a, te), a, &te_e(k, a, te), g));
    }
    if let Some(gs) = spine_args(g, "glue", 5) {
        return Some(gs[4].clone());
    }
    if let V::Sys(bs) = &**g {
        return Some(k.sys(
            bs.iter().map(|(f, w)| (f.clone(), unglue_v(k, a, phi, te, w))).collect(),
        ));
    }
    None
}

pub(crate) fn hcomp_type(k: &Kernel, psi: &Rc<V>, u: &Rc<V>, u0: &Rc<V>) -> Rc<V> {
    let u1 = k.apply(u.clone(), fone());
    let line = {
        let u = u.clone();
        abs(k, "i", move |i| k.apply(u.clone(), fneg(k, i)))
    };
    let e = transp_eqs(k, &line);
    let te = sys_v(k, vec![(psi.clone(), Rc::new(V::Pair(u1, e)))]);
    app_chain(k, "Glue", &[u0.clone(), psi.clone(), te])
}

pub(crate) fn hcomp_glue(
    k: &Kernel,
    a: &Rc<V>,
    phi: &Rc<V>,
    te: &Rc<V>,
    psi: &Rc<V>,
    u: &Rc<V>,
    u0: &Rc<V>,
) -> Rc<V> {
    let t = te_t(k, a, te);
    let e = te_e(k, a, te);
    let t1 = hcomp_v(k, &t, psi, u, u0);
    let walls = {
        let (a, phi, te, psi, u, u0, t, e) =
            (a.clone(), phi.clone(), te.clone(), psi.clone(), u.clone(), u0.clone(), t.clone(), e.clone());
        abs(k, "i", move |i| {
            let mut bs = Vec::new();
            if !is_zero(k, &psi) {
                let ui = k.apply(u.clone(), i.clone());
                bs.push((psi.clone(), sys_map(k, &ui, &|w| unglue_v(k, &a, &phi, &te, w))));
            }
            let fill = hfill_v(k, &t, &psi, &u, &u0, i);
            bs.push((phi.clone(), equiv_fun(k, &t, &a, &e, &fill)));
            sys_v(k, bs)
        })
    };
    let base = unglue_v(k, a, phi, te, u0);
    let a1 = hcomp_v(k, a, &fmax(k, psi, phi), &walls, &base);
    glue_v(k, a, phi, te, &t1, &a1)
}

pub(crate) fn transp_glue(
    k: &Kernel,
    r: &Rigid,
    a_r: &Rc<V>,
    phi_r: &Rc<V>,
    te_r: &Rc<V>,
    psi: &Rc<V>,
    u0: &Rc<V>,
) -> Rc<V> {
    let rn = r.name.clone();
    let a_at = |x: &Rc<V>| rebind(k, &rn, a_r, x);
    let phi_at = |x: &Rc<V>| rebind(k, &rn, phi_r, x);
    let te_at = |x: &Rc<V>| rebind(k, &rn, te_r, x);
    let t_at = |x: &Rc<V>| te_t(k, &a_at(x), &te_at(x));
    let e_at = |x: &Rc<V>| te_e(k, &a_at(x), &te_at(x));

    let (z, o) = (fzero(), fone());
    let (a_0, phi_0, te_0) = (a_at(&z), phi_at(&z), te_at(&z));
    let (a_1, phi_1, te_1) = (a_at(&o), phi_at(&o), te_at(&o));
    let t_1 = t_at(&o);
    let e_1 = e_at(&o);

    let a_line = abs(k, "i", |i| a_at(i));
    let a0 = unglue_v(k, &a_0, &phi_0, &te_0, u0);
    let fa = ival(k, phi_r).forall_atom(&k.key_of(&r.val));
    let fa_v = Rc::new(V::Formula(fa.clone()));

    let a0c = a0.clone();
    let a1 = comp_v(k, &a_line, psi, &abs(k, "i", move |_| a0c.clone()), &a0);

    let f1 = eqs_fun(k, &t_1, &a_1, &e_1);
    let fib_ty = fiber_ty(k, &t_1, &a_1, &f1, &a1);
    let c = k.apply(eqs_proof(k, &t_1, &a_1, &e_1), a1.clone());

    let fa_pair = if fa.is_zero() {
        None
    } else {
        let tt = |i: &Rc<V>| {
            let line = {
                let i = i.clone();
                abs(k, "k", move |kk| t_at(&fmin(k, &i, kk)))
            };
            transp_v(k, &line, &fmax(k, psi, &fneg(k, i)), u0)
        };
        let t1p = tt(&o);
        let omega = abs(k, "k", |j| {
            let walls = abs(k, "i", |i| {
                let fi = equiv_fun(k, &t_at(i), &a_at(i), &e_at(i), &tt(i));
                sys_v(k, vec![(psi.clone(), a0.clone()), (fneg(k, j), fi)])
            });
            comp_v(k, &a_line, &fmax(k, psi, &fneg(k, j)), &walls, &a0)
        });
        Some(Rc::new(V::Pair(t1p, omega)))
    };
    let a1c = a1.clone();
    let psi_pair = Rc::new(V::Pair(u0.clone(), abs(k, "k", move |_| a1c.clone())));

    let mut fib_walls = Vec::new();
    if let Some(p) = fa_pair {
        fib_walls.push((fa_v.clone(), p));
    }
    if !is_zero(k, psi) {
        fib_walls.push((psi.clone(), psi_pair));
    }
    let fib = extend_fiber(k, &fib_ty, &c, fib_walls);
    let fib_fam = {
        let (f1, a1, a_1) = (f1.clone(), a1.clone(), a_1.clone());
        abs(k, "x", move |x| path_v(k, &a_1, &k.apply(f1.clone(), x.clone()), &a1))
    };
    let t1 = first_v(k, &t_1, &fib_fam, &fib);
    if is_one(&phi_1) {
        return t1;
    }
    let alpha = second_v(k, &t_1, &fib_fam, &fib);
    let f1t1 = k.apply(f1.clone(), t1.clone());
    let walls = abs(k, "j", |j| {
        sys_v(
            k,
            vec![
                (phi_1.clone(), papp_v(k, &alpha, &fneg(k, j), &f1t1, &a1)),
                (psi.clone(), a1.clone()),
            ],
        )
    });
    let a1p = hcomp_v(k, &a_1, &fmax(k, &phi_1, psi), &walls, &a1);
    glue_v(k, &a_1, &phi_1, &te_1, &t1, &a1p)
}

pub(crate) fn side_glue(
    k: &Kernel,
    c: &Ctx,
    a: &Rc<V>,
    phi: &Rc<V>,
    te: &Rc<V>,
    t: &Rc<V>,
    x: &Rc<V>,
) -> Result<(), String> {
    let image = equiv_fun(k, &te_t(k, a, te), a, &te_e(k, a, te), t);
    if k.conv_ctx(&c.assume(phi.clone()), x, &image) {
        Ok(())
    } else {
        Err(format!("`glue` argument does not match the equivalence on `{}`", k.disp_face(phi)))
    }
}

pub(crate) fn display_arity(head: &str) -> Option<usize> {
    match head {
        "Glue" => Some(3),
        "glue" => Some(5),
        "unglue" => Some(4),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::check::{elaborate, Ctx, Env, Globals, Kernel, V};
    use crate::interval::Formula;
    use crate::lexer::Lexer;

    const SRC: &str = "\
axiom Nat : Type;
axiom zero : Nat;
axiom Bool : Type;
axiom true : Bool;
axiom false : Bool;
rule transp (\\i. Bool) ?phi ?x := x;
rule hcomp Bool (\\i. []) ?x := x;
let refl : forall A : Type. forall a : A. a = a := \\A. \\a. \\i. a;
axiom U : I -> Type;
axiom b : Bool;
let fiber : forall A : Type. forall B : Type. (A -> B) -> B -> Type :=
    \\A. \\B. \\f. \\y. exists x : A. f x = y;

let isContr : Type -> Type :=
    \\C. exists c : C. forall z : C. c = z;

let isEquiv : forall A : Type. forall B : Type. (A -> B) -> Type :=
    \\A. \\B. \\f. forall y : B. isContr (fiber A B f y);

let Equiv : Type -> Type -> Type :=
    \\A. \\B. exists f : A -> B. isEquiv A B f;

let equivFun : forall A : Type. forall B : Type. Equiv A B -> A -> B :=
    \\A. \\B. \\e. first (A -> B) (\\f. isEquiv A B f) e;

let equivProof : forall A : Type. forall B : Type. forall e : Equiv A B.
                 forall y : B. isContr (fiber A B (equivFun A B e) y) :=
    \\A. \\B. \\e. second (A -> B) (\\f. isEquiv A B f) e;

let idIsEquiv : forall A : Type. isEquiv A A (\\x. x) :=
    \\A. \\y.
      [ [y, \\i. y],
        \\z. \\i. [ second A (\\x. x = y) z (neg i),
                  \\j. second A (\\x. x = y) z (max (neg i) j) ] ];

let idEquiv : forall A : Type. Equiv A A :=
    \\A. [\\x. x, idIsEquiv A];
axiom e : Equiv Nat Bool;
let H : I -> Type := \\i. Glue Bool [i = 0 |-> [Nat, e]];
let G : I -> Type := \\i. Glue Bool [i = 1 |-> [Bool, idEquiv Bool]];
let tg : forall j : I. G j -> G j := \\j. \\g. transp (\\i. G j) 0 g;
let tq : forall j : I. G j -> G j := \\j. \\g. transp (\\i. G j) 1 g;
let hg : forall j : I. G j -> G j := \\j. \\g. hcomp (G j) (\\k. [true |-> g]) g;
";

    fn globals(src: &str) -> Globals {
        let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        for s in stmts {
            elaborate(&mut g, s, &mut goals).expect("checks");
        }
        g
    }

    fn eval_nf(g: &Globals, term: &str) -> String {
        let k = Kernel::new(g);
        let t = crate::tt::TermParser::new().parse(Lexer::new(term)).expect("parses");
        let (t_e, _) = k.infer(&Ctx::new(), &t).expect("infers");
        k.nf(&k.eval(&Env::default(), &t_e))
    }

    fn fails(src: &str) -> String {
        let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        for s in stmts {
            if let Err(e) = elaborate(&mut g, s, &mut goals) {
                return e;
            }
        }
        panic!("expected an error");
    }

    #[test]
    fn boundaries() {
        let g = globals(SRC);
        assert_eq!(eval_nf(&g, "hg 1 b"), "b");
        let k = Kernel::new(&g);
        let gv = k.rigid_value("g");
        for name in ["tq", "hg"] {
            let f = g.get(name).unwrap().value.clone().unwrap();
            let v = k.apply(k.apply(f, k.rigid_value("j")), gv.clone());
            assert!(k.conv(&v, &gv), "{name}");
        }
        assert_eq!(eval_nf(&g, "hcomp Type (\\i. [true |-> U i]) (U 0)"), "U 1");
        assert_eq!(eval_nf(&g, "hcomp Type (\\k. []) Nat"), "Glue Nat []");
    }

    #[test]
    fn transp_with_constant_face_agrees_with_transp_in_t() {
        let g = globals(SRC);
        let k = Kernel::new(&g);
        let tg = g.get("tg").unwrap().value.clone().unwrap();
        let v = k.apply(k.apply(tg, k.rigid_value("j")), k.rigid_value("g"));
        assert!(matches!(&*v, V::Neutral { head, .. } if head == "glue"));
        let one = Rc::new(V::Formula(Formula::one()));
        let t = k.eval(&Env::default(), &crate::ast::Term::Var("true".to_string()));
        let v1 = k.subst_rigid(&k.subst_rigid(&v, "j", &one), "g", &t);
        assert_eq!(k.nf(&v1), "true");
        assert_eq!(eval_nf(&g, "transp (\\i. Bool) 0 true"), "true");
    }

    #[test]
    fn unglue_glue_and_eta() {
        globals(&format!(
            "{SRC} check (\\i : I. \\x : Bool. refl Bool x) \
               : forall i : I. forall x : Bool. unglue (glue [i = 1 |-> x] x : G i) = x; \
             check (\\i : I. \\x : G i. refl (G i) x) \
               : forall i : I. forall x : G i. x = (glue [i = 1 |-> x] (unglue x) : G i);"
        ));
    }

    #[test]
    fn error_messages() {
        let e = fails(&format!("{SRC} check Glue Bool : Type;"));
        assert!(e.contains("`Glue` must be applied to a type and a system"), "{e}");
        let e = fails(&format!("{SRC} check glue [true |-> true] true : Bool;"));
        assert!(e.contains("`glue` must be checked against a `Glue` type, not `Bool`"), "{e}");
        let e = fails(&format!("{SRC} eval glue [true |-> true] true;"));
        assert!(e.contains("cannot infer the type of `glue`"), "{e}");
        let e = fails(&format!("{SRC} eval unglue true;"));
        assert!(e.contains("`unglue` expects an element of a `Glue` type, but `true` has type `Bool`"), "{e}");
        let e = fails(&format!(
            "{SRC} check (\\i : I. glue [i = 1 |-> true] false) : forall i : I. G i;"
        ));
        assert!(e.contains("`glue` argument does not match the equivalence on `i = 1`"), "{e}");
    }

    #[test]
    fn no_reserved_library_names() {
        globals("axiom Equiv : Type; axiom fiber : Type; axiom idEquiv : Type; axiom lineToEquiv : Type;");
    }

    fn reparse(k: &Kernel, v: &Rc<V>) -> crate::ast::Term {
        crate::tt::TermParser::new().parse(Lexer::new(&k.nf(v))).expect("normal form parses")
    }

    const TRANSPORT_LIB: &str = "\
let isEquivTransport : forall A : I -> Type. isEquiv (A 0) (A 1) (transp A 0) :=
    \\A. transp (\\i. isEquiv (A 0) (A i) (transp (\\j. A (min i j)) (neg i))) 0
               (idIsEquiv (A 0));
let lineToEquiv : forall A : I -> Type. Equiv (A 0) (A 1) :=
    \\A. [transp A 0, isEquivTransport A];
axiom X : Type;
";

    #[test]
    fn kernel_proofs_typecheck() {
        let g = globals(&format!("{SRC}{TRANSPORT_LIB}"));
        let k = Kernel::new(&g);
        let var = |t: &str| {
            let t = crate::tt::TermParser::new().parse(Lexer::new(t)).expect("parses");
            k.eval(&Env::default(), &t)
        };
        let x = var("X");
        let id = super::abs(&k, "x", |v| v.clone());
        let ide = Rc::new(V::Pair(id, super::id_is_equiv(&k, &x)));
        k.check(&Ctx::new(), &reparse(&k, &ide), &super::eqs_ty(&k, &x, &x)).expect("id_is_equiv");
        assert!(k.conv(&ide, &var("idEquiv X")), "id_is_equiv agrees with the library");
        assert!(k.conv(&super::eqs_ty(&k, &x, &x), &var("Equiv X X")), "eqs_ty agrees with the library");
        let u = var("U");
        assert!(k.conv(&super::transp_eqs(&k, &u), &var("lineToEquiv U")), "transp_eqs agrees with the library");
        assert!(!k.conv(&super::transp_eqs(&k, &u), &var("lineToEquiv (\\i. U (neg i))")));
    }
}
