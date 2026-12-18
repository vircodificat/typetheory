//! Kan operations: `transp`, `hcomp`, `hfill` and `comp`.
//!
//! The kernel's own Kan rules live here. They fire before user rules (see
//! `stuck`), build their results with the value helpers below, and never
//! check side conditions on the terms they construct: those are correct by
//! construction. User rules attached to `transp`/`hcomp` are reached by
//! returning `None`, which lets the ordinary rule machinery take over.

use std::rc::Rc;

use crate::check::{Ctx, Env, Kernel, V};
use crate::interval::Formula;

// ---------------------------------------------------------------- values

fn neutral(head: &str) -> Rc<V> {
    Rc::new(V::Neutral { head: head.to_string(), spine: Vec::new() })
}

fn always() -> Rc<V> {
    neutral("always")
}

fn fzero() -> Rc<V> {
    Rc::new(V::Formula(Formula::zero()))
}

fn fone() -> Rc<V> {
    Rc::new(V::Formula(Formula::one()))
}

fn is_one(v: &Rc<V>) -> bool {
    matches!(&**v, V::Formula(f) if f.is_one())
}

fn ival(k: &Kernel, v: &Rc<V>) -> Formula {
    match &**v {
        V::Formula(f) => f.clone(),
        V::Neutral { .. } => Formula::atom(k, v.clone()),
        // Interval arguments are always formulas or neutral atoms; anything
        // else cannot occur in a well-typed application.
        _ => Formula::zero(),
    }
}

fn fmax(k: &Kernel, a: &Rc<V>, b: &Rc<V>) -> Rc<V> {
    Rc::new(V::Formula(ival(k, a).max(&ival(k, b))))
}

fn fmin(k: &Kernel, a: &Rc<V>, b: &Rc<V>) -> Rc<V> {
    Rc::new(V::Formula(ival(k, a).min(&ival(k, b))))
}

fn fneg(k: &Kernel, a: &Rc<V>) -> Rc<V> {
    Rc::new(V::Formula(ival(k, a).neg()))
}

/// A fresh rigid interval (or term) variable, used to inspect and rebuild
/// values.
struct Rigid {
    name: String,
    val: Rc<V>,
}

impl Rigid {
    fn new(k: &Kernel, hint: &str) -> Rigid {
        let name = k.fresh(hint);
        Rigid { val: k.rigid_value(&name), name }
    }
}

/// Quote `v` in Roundtrip mode and re-evaluate it with the rigid `r` bound
/// to `j`. This turns the value `A r` into the value `A j`.
fn rebind(k: &Kernel, r: &str, v: &Rc<V>, j: &Rc<V>) -> Rc<V> {
    let t = k.quote_roundtrip(v);
    let env = Env::default().extend(r, j.clone());
    k.eval(&env, &t)
}

/// Abstract over a fresh rigid: apply `f` to it, quote the result in
/// Roundtrip mode, and wrap it in a `Lam` binding the rigid's unique name.
/// This works because the rigid has a unique name: every occurrence of it in
/// the quoted body is re-bound when the lambda is applied.
fn abs(k: &Kernel, hint: &str, f: impl Fn(&Rc<V>) -> Rc<V>) -> Rc<V> {
    let name = k.fresh(hint);
    let r = k.rigid_value(&name);
    let body = f(&r);
    let t = k.quote_roundtrip(&body);
    Rc::new(V::Lam { binder: name, body: Rc::new(t), env: Env::default(), face: None })
}

/// Like `abs`, but the binder is a partial-element binder with a face.
fn face_abs(k: &Kernel, hint: &str, face: &Rc<V>, f: impl Fn(&Rc<V>) -> Rc<V>) -> Rc<V> {
    let name = k.fresh(hint);
    let r = k.rigid_value(&name);
    let body = f(&r);
    let t = k.quote_roundtrip(&body);
    Rc::new(V::Lam {
        binder: name,
        body: Rc::new(t),
        env: Env::default(),
        face: Some(face.clone()),
    })
}

fn app_chain(k: &Kernel, head: &str, args: &[Rc<V>]) -> Rc<V> {
    let mut v = neutral(head);
    for a in args {
        v = k.apply(v, a.clone());
    }
    v
}

fn transp_v(k: &Kernel, line: &Rc<V>, phi: &Rc<V>, a: &Rc<V>) -> Rc<V> {
    app_chain(k, "transp", &[line.clone(), phi.clone(), a.clone()])
}

fn hcomp_v(k: &Kernel, a: &Rc<V>, phi: &Rc<V>, u: &Rc<V>, u0: &Rc<V>) -> Rc<V> {
    app_chain(k, "hcomp", &[a.clone(), phi.clone(), u.clone(), u0.clone()])
}

fn hfill_v(k: &Kernel, a: &Rc<V>, phi: &Rc<V>, u: &Rc<V>, u0: &Rc<V>, i: &Rc<V>) -> Rc<V> {
    // hfill A phi u u0 i =
    //   hcomp A (max phi (neg i))
    //     (\j. either phi (neg i) (\o. A) (\o. u (min i j) always) (\o. u0))
    //     u0
    let ni = fneg(k, i);
    let psi = fmax(k, phi, &ni);
    let system = {
        let u = u.clone();
        let u0 = u0.clone();
        let i = i.clone();
        let a = a.clone();
        let phi = phi.clone();
        let psi2 = psi.clone();
        abs(k, "j", move |j| {
            let b1 = {
                let u = u.clone();
                let i = i.clone();
                let j = j.clone();
                face_abs(k, "o", &phi, move |_o| {
                    k.apply(k.apply(u.clone(), fmin(k, &i, &j)), always())
                })
            };
            let b2 = {
                let u0 = u0.clone();
                let ni = fneg(k, &i);
                face_abs(k, "o", &ni, move |_o| u0.clone())
            };
            let fam = {
                let a = a.clone();
                let psi3 = psi2.clone();
                face_abs(k, "o", &psi3, move |_o| a.clone())
            };
            let ni = fneg(k, &i);
            app_chain(k, "or", &[phi.clone(), ni, fam, b1, b2])
        })
    };
    hcomp_v(k, a, &psi, &system, u0)
}

fn comp_v(k: &Kernel, line: &Rc<V>, phi: &Rc<V>, u: &Rc<V>, u0: &Rc<V>) -> Rc<V> {
    // comp A phi u u0 =
    //   hcomp (A i1) phi
    //     (\i. \o. transp (\j. A (max i j)) i (u i always))
    //     (transp A i0 u0)
    let a_i1 = k.apply(line.clone(), fone());
    let system = {
        let u = u.clone();
        let line = line.clone();
        let phi = phi.clone();
        abs(k, "i", move |i| {
            let ui = k.apply(u.clone(), i.clone());
            let uia = k.apply(ui, always());
            let line2 = {
                let line = line.clone();
                let i = i.clone();
                abs(k, "j", move |j| k.apply(line.clone(), fmax(k, &i, &j)))
            };
            let phi2 = phi.clone();
            let t = transp_v(k, &line2, &i, &uia);
            face_abs(k, "o", &phi2, move |_o| t.clone())
        })
    };
    let base = transp_v(k, line, &fzero(), u0);
    hcomp_v(k, &a_i1, phi, &system, &base)
}

fn first_v(k: &Kernel, a: &Rc<V>, p: &Rc<V>, x: &Rc<V>) -> Rc<V> {
    app_chain(k, "first", &[a.clone(), p.clone(), x.clone()])
}

fn second_v(k: &Kernel, a: &Rc<V>, p: &Rc<V>, x: &Rc<V>) -> Rc<V> {
    app_chain(k, "second", &[a.clone(), p.clone(), x.clone()])
}

fn papp_v(k: &Kernel, p: &Rc<V>, r: &Rc<V>, left: &Rc<V>, right: &Rc<V>) -> Rc<V> {
    k.apply_path_value(p.clone(), r.clone(), left.clone(), right.clone())
}

fn is_i(v: &Rc<V>) -> bool {
    matches!(&**v, V::Neutral { head, spine } if head == "I" && spine.is_empty())
}

// ------------------------------------------------------------- reduction

pub fn b_transp(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let line = &args[0];
    let phi = &args[1];
    let a0 = &args[2];
    // Generic boundary rule: `transp A phi a ≡ a` when phi is i1.
    if is_one(phi) {
        return Some(a0.clone());
    }
    let r = Rigid::new(k, "i");
    let lr = k.apply(line.clone(), r.val.clone());
    match &*lr {
        // `L i = forall x : A i. B i x` with A not the interval:
        //   v i  = transp (\j. A (max i (neg j))) (max phi i) x1
        //   transp L phi f = \x1. transp (\i. B i (v i)) phi (f (v i0))
        V::Pi { binder, dom, cod, env } if !is_i(dom) => {
            let dom = dom.clone();
            let binder = binder.clone();
            let cod = cod.clone();
            let env = env.clone();
            let rname = r.name.clone();
            let phi = phi.clone();
            let a0 = a0.clone();
            Some(abs(k, "x", move |x1| {
                // v i = transp (\j. A (max i (neg j))) (max phi i) x1
                let v = {
                    let x1 = x1.clone();
                    let dom = dom.clone();
                    let rname = rname.clone();
                    let phi = phi.clone();
                    abs(k, "i", move |i| {
                        let line = {
                            let dom = dom.clone();
                            let i = i.clone();
                            let rname = rname.clone();
                            abs(k, "j", move |j| {
                                rebind(k, &rname, &dom, &fmax(k, &i, &fneg(k, j)))
                            })
                        };
                        let face = fmax(k, &phi, &i);
                        transp_v(k, &line, &face, &x1)
                    })
                };
                let bline = {
                    let v = v.clone();
                    let binder = binder.clone();
                    let cod = cod.clone();
                    let env = env.clone();
                    let rname = rname.clone();
                    abs(k, "i", move |i| {
                        let vi = k.apply(v.clone(), i.clone());
                        k.eval(&env.extend(&binder, vi).extend(&rname, i.clone()), &cod)
                    })
                };
                let vi0 = k.apply(v.clone(), fzero());
                let fi0 = k.apply(a0.clone(), vi0);
                transp_v(k, &bline, &phi, &fi0)
            }))
        }
        // `L i = forall x : I. B i x`: the interval is constant, so no
        // domain coerce is needed:
        //   transp L phi f = \x. transp (\i. B i x) phi (f x)
        V::Pi { binder, dom, cod, env } if is_i(dom) => {
            let binder = binder.clone();
            let cod = cod.clone();
            let env = env.clone();
            let rname = r.name.clone();
            let phi = phi.clone();
            let a0 = a0.clone();
            Some(abs(k, "x", move |x| {
                let bline = {
                    let x = x.clone();
                    let binder = binder.clone();
                    let cod = cod.clone();
                    let env = env.clone();
                    let rname = rname.clone();
                    abs(k, "i", move |i| {
                        k.eval(&env.extend(&binder, x.clone()).extend(&rname, i.clone()), &cod)
                    })
                };
                let fx = k.apply(a0.clone(), x.clone());
                transp_v(k, &bline, &phi, &fx)
            }))
        }
        // `L i = exists x : A i. B i x`:
        //   u i = transp (\j. A (min i j)) (max phi (neg i)) (first (A i0) (B i0) p)
        //   transp L phi p = [u i1, transp (\i. B i (u i)) phi (second (A i0) (B i0) p)]
        V::Sigma { binder, dom, cod, env } => {
            let dom = dom.clone();
            let binder = binder.clone();
            let cod = cod.clone();
            let env = env.clone();
            let rname = r.name.clone();
            let phi = phi.clone();
            let a0 = a0.clone();
            let a_i0 = rebind(k, &rname, &dom, &fzero());
            let b_i0 = {
                let binder = binder.clone();
                let cod = cod.clone();
                let env = env.clone();
                abs(k, "x", move |x| {
                    k.eval(&env.extend(&binder, x.clone()), &cod)
                })
            };
            let p1 = first_v(k, &a_i0, &b_i0, &a0);
            let p2 = second_v(k, &a_i0, &b_i0, &a0);
            let u = {
                let p1 = p1.clone();
                let dom = dom.clone();
                let rname = rname.clone();
                let phi = phi.clone();
                abs(k, "i", move |i| {
                    let line = {
                        let dom = dom.clone();
                        let i = i.clone();
                        let rname = rname.clone();
                        abs(k, "j", move |j| {
                            rebind(k, &rname, &dom, &fmin(k, &i, &j))
                        })
                    };
                    let face = fmax(k, &phi, &fneg(k, &i));
                    transp_v(k, &line, &face, &p1)
                })
            };
            let u_i1 = k.apply(u.clone(), fone());
            let second = {
                let u = u.clone();
                let binder = binder.clone();
                let cod = cod.clone();
                let env = env.clone();
                let rname = rname.clone();
                abs(k, "i", move |i| {
                    let vi = k.apply(u.clone(), i.clone());
                    k.eval(&env.extend(&binder, vi).extend(&rname, i.clone()), &cod)
                })
            };
            let second = transp_v(k, &second, &phi, &p2);
            Some(Rc::new(V::Pair(u_i1, second)))
        }
        // `L i = PathP (P i) (a i) (b i)`:
        //   transp L phi p = \j. comp (\i. P i j) (max phi (max (neg j) j))
        //     (\i. either phi (max (neg j) j) (\o. P i j)
        //            (\o. p j)
        //            (either (neg j) j (\o. P i j) (\o. a i) (\o. b i)))
        //     (p j)
        V::PathP { line, left, right } => {
            let line = line.clone();
            let left = left.clone();
            let right = right.clone();
            let rname = r.name.clone();
            let phi = phi.clone();
            let a0 = a0.clone();
            Some(abs(k, "j", move |j| {
                let pj = fmax(k, &fneg(k, &j), &j);
                let psi = fmax(k, &phi, &pj);
                let comp_line = {
                    let line = line.clone();
                    let j = j.clone();
                    let rname = rname.clone();
                    abs(k, "i", move |i| {
                        let p_i = rebind(k, &rname, &line, &i);
                        k.apply(p_i, j.clone())
                    })
                };
                let a_i0 = rebind(k, &rname, &left, &fzero());
                let b_i0 = rebind(k, &rname, &right, &fzero());
                let base = papp_v(k, &a0, &j, &a_i0, &b_i0);
                let system = {
                    let line = line.clone();
                    let left = left.clone();
                    let right = right.clone();
                    let j = j.clone();
                    let rname = rname.clone();
                    let phi = phi.clone();
                    let pj = pj.clone();
                    let psi = psi.clone();
                    let base = base.clone();
                    abs(k, "i", move |i| {
                        let p_i = rebind(k, &rname, &line, &i);
                        let p_ij = k.apply(p_i, j.clone());
                        let a_i = rebind(k, &rname, &left, &i);
                        let b_i = rebind(k, &rname, &right, &i);
                        let inner_fam = {
                            let p_ij = p_ij.clone();
                            let nj = fneg(k, &j);
                            face_abs(k, "o", &nj, move |_o| p_ij.clone())
                        };
                        let inner_b1 = {
                            let a_i = a_i.clone();
                            let nj = fneg(k, &j);
                            face_abs(k, "o", &nj, move |_o| a_i.clone())
                        };
                        let inner_b2 = {
                            let b_i = b_i.clone();
                            let j = j.clone();
                            face_abs(k, "o", &j, move |_o| b_i.clone())
                        };
                        let inner = app_chain(
                            k,
                            "or",
                            &[fneg(k, &j), j.clone(), inner_fam, inner_b1, inner_b2],
                        );
                        let fam = {
                            let p_ij = p_ij.clone();
                            let psi2 = psi.clone();
                            face_abs(k, "o", &psi2, move |_o| p_ij.clone())
                        };
                        let b1 = {
                            let base = base.clone();
                            let psi2 = psi.clone();
                            face_abs(k, "o", &psi2, move |_o| base.clone())
                        };
                        app_chain(k, "or", &[phi.clone(), pj.clone(), fam, b1, inner])
                    })
                };
                comp_v(k, &comp_line, &psi, &system, &base)
            }))
        }
        // `transp L phi A = A` at `Type`.
        V::Type => Some(a0.clone()),
        // A user type or a type variable: fall through to user rules.
        _ => None,
    }
}

pub fn b_hcomp(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    let a = &args[0];
    let phi = &args[1];
    let u = &args[2];
    let u0 = &args[3];
    // Generic boundary rule: `hcomp A phi u u0 ≡ u i1 always` when phi is i1.
    if is_one(phi) {
        let lid = k.apply(u.clone(), fone());
        return Some(k.apply(lid, always()));
    }
    match &**a {
        // `A = forall x : A1. B x`:
        //   hcomp A phi u f = \x. hcomp (B x) phi (\i. \o. u i o x) (f x)
        V::Pi { binder, cod, env, .. } => {
            let binder = binder.clone();
            let cod = cod.clone();
            let env = env.clone();
            let phi = phi.clone();
            let u = u.clone();
            let u0 = u0.clone();
            Some(abs(k, "x", move |x| {
                let bx = k.eval(&env.extend(&binder, x.clone()), &cod);
                let system = {
                    let u = u.clone();
                    let x = x.clone();
                    let phi = phi.clone();
                    abs(k, "i", move |i| {
                        let ui = k.apply(u.clone(), i.clone());
                        let body = {
                            let ui = ui.clone();
                            let x = x.clone();
                            face_abs(k, "o", &phi, move |o| {
                                k.apply(k.apply(ui.clone(), o.clone()), x.clone())
                            })
                        };
                        body
                    })
                };
                let fx = k.apply(u0.clone(), x.clone());
                hcomp_v(k, &bx, &phi, &system, &fx)
            }))
        }
        // `A = exists x : A1. B x`:
        //   a i = hfill A1 phi (\i. \o. first A1 B (u i o)) (first A1 B p) i
        //   hcomp A phi u p = [a i1, comp (\i. B (a i)) phi (\i. \o. second A1 B (u i o)) (second A1 B p)]
        V::Sigma { binder, dom, cod, env } => {
            let a1 = dom.clone();
            let fam = Rc::new(V::Lam {
                binder: binder.clone(),
                body: cod.clone(),
                env: env.clone(),
                face: None,
            });
            let phi = phi.clone();
            let u = u.clone();
            let u0 = u0.clone();
            let system1 = {
                let u = u.clone();
                let a1 = a1.clone();
                let fam = fam.clone();
                let phi = phi.clone();
                abs(k, "i", move |i| {
                    let ui = k.apply(u.clone(), i.clone());
                    let body = {
                        let ui = ui.clone();
                        let a1 = a1.clone();
                        let fam = fam.clone();
                        let phi = phi.clone();
                        face_abs(k, "o", &phi, move |o| {
                            let uio = k.apply(ui.clone(), o.clone());
                            first_v(k, &a1, &fam, &uio)
                        })
                    };
                    body
                })
            };
            let base1 = first_v(k, &a1, &fam, &u0);
            let a_i1 = hfill_v(k, &a1, &phi, &system1, &base1, &fone());
            let comp_line = {
                let a1 = a1.clone();
                let fam = fam.clone();
                let phi = phi.clone();
                let system1 = system1.clone();
                let base1 = base1.clone();
                abs(k, "i", move |i| {
                    let ai = hfill_v(k, &a1, &phi, &system1, &base1, &i);
                    k.apply(fam.clone(), ai)
                })
            };
            let system2 = {
                let u = u.clone();
                let a1 = a1.clone();
                let fam = fam.clone();
                let phi = phi.clone();
                abs(k, "i", move |i| {
                    let ui = k.apply(u.clone(), i.clone());
                    let body = {
                        let ui = ui.clone();
                        let a1 = a1.clone();
                        let fam = fam.clone();
                        let phi = phi.clone();
                        face_abs(k, "o", &phi, move |o| {
                            let uio = k.apply(ui.clone(), o.clone());
                            second_v(k, &a1, &fam, &uio)
                        })
                    };
                    body
                })
            };
            let base2 = second_v(k, &a1, &fam, &u0);
            let snd = comp_v(k, &comp_line, &phi, &system2, &base2);
            Some(Rc::new(V::Pair(a_i1, snd)))
        }
        // `A = PathP P a b` with P : I -> Type:
        //   hcomp A phi u p = \j. hcomp (P j) (max phi (max (neg j) j))
        //     (\i. either phi (max (neg j) j) (\o. P j)
        //            (\o. u i o j)
        //            (either (neg j) j (\o. P j) (\o. a) (\o. b)))
        //     (p j)
        V::PathP { line, left, right } => {
            let line = line.clone();
            let left = left.clone();
            let right = right.clone();
            let phi = phi.clone();
            let u = u.clone();
            let u0 = u0.clone();
            Some(abs(k, "j", move |j| {
                let pj = fmax(k, &fneg(k, &j), &j);
                let psi = fmax(k, &phi, &pj);
                let p_j = k.apply(line.clone(), j.clone());
                let base = papp_v(k, &u0, &j, &left, &right);
                let system = {
                    let u = u.clone();
                    let left = left.clone();
                    let right = right.clone();
                    let j = j.clone();
                    let phi = phi.clone();
                    let pj = pj.clone();
                    let psi = psi.clone();
                    let p_j = p_j.clone();
                    abs(k, "i", move |i| {
                        let ui = k.apply(u.clone(), i.clone());
                        let inner_fam = {
                            let p_j = p_j.clone();
                            let nj = fneg(k, &j);
                            face_abs(k, "o", &nj, move |_o| p_j.clone())
                        };
                        let inner_b1 = {
                            let left = left.clone();
                            let nj = fneg(k, &j);
                            face_abs(k, "o", &nj, move |_o| left.clone())
                        };
                        let inner_b2 = {
                            let right = right.clone();
                            let j = j.clone();
                            face_abs(k, "o", &j, move |_o| right.clone())
                        };
                        let inner = app_chain(
                            k,
                            "or",
                            &[fneg(k, &j), j.clone(), inner_fam, inner_b1, inner_b2],
                        );
                        let fam = {
                            let p_j = p_j.clone();
                            let psi2 = psi.clone();
                            face_abs(k, "o", &psi2, move |_o| p_j.clone())
                        };
                        let b1 = {
                            let ui = ui.clone();
                            let j = j.clone();
                            let left = left.clone();
                            let right = right.clone();
                            let psi2 = psi.clone();
                            face_abs(k, "o", &psi2, move |o| {
                                let uio = k.apply(ui.clone(), o.clone());
                                papp_v(k, &uio, &j, &left, &right)
                            })
                        };
                        app_chain(k, "or", &[phi.clone(), pj.clone(), fam, b1, inner])
                    })
                };
                hcomp_v(k, &p_j, &psi, &system, &base)
            }))
        }
        // `Type`: stuck until Glue (stage 5). `Neutral`: fall through to
        // user rules, otherwise a formal composition.
        _ => None,
    }
}

pub fn b_hfill(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(hfill_v(k, &args[0], &args[1], &args[2], &args[3], &args[4]))
}

pub fn b_comp(k: &Kernel, args: &[Rc<V>]) -> Option<Rc<V>> {
    Some(comp_v(k, &args[0], &args[1], &args[2], &args[3]))
}

// ------------------------------------------------------- side conditions

/// `transp A phi`: take a fresh `i : I`; under `phi`, `A i ≡ A i0`.
pub fn side_transp(k: &Kernel, c: &Ctx, args: &[Rc<V>]) -> Result<(), String> {
    let a = &args[0];
    let phi = &args[1];
    let i = Rigid::new(k, "i");
    let a_i = k.apply(a.clone(), i.val.clone());
    let a_i0 = k.apply(a.clone(), fzero());
    let c2 = c.assume(phi.clone());
    if k.conv_ctx(&c2, &a_i, &a_i0) {
        Ok(())
    } else {
        Err(format!("`transp` line is not constant on `{}`", k.disp(phi)))
    }
}

/// `hcomp A phi u u0` (and `hfill`, `comp`): under `phi`, `u i0 always ≡ u0`.
fn side_lid(
    k: &Kernel,
    c: &Ctx,
    args: &[Rc<V>],
    name: &str,
) -> Result<(), String> {
    let phi = &args[1];
    let u = &args[2];
    let u0 = &args[3];
    let ui0 = k.apply(u.clone(), fzero());
    let ui0 = k.apply(ui0, always());
    let c2 = c.assume(phi.clone());
    if k.conv_ctx(&c2, &ui0, u0) {
        Ok(())
    } else {
        Err(format!("`{}` base does not match the system on `{}`", name, k.disp(phi)))
    }
}

pub fn side_hcomp(k: &Kernel, c: &Ctx, args: &[Rc<V>]) -> Result<(), String> {
    side_lid(k, c, args, "hcomp")
}

pub fn side_hfill(k: &Kernel, c: &Ctx, args: &[Rc<V>]) -> Result<(), String> {
    side_lid(k, c, args, "hfill")
}

pub fn side_comp(k: &Kernel, c: &Ctx, args: &[Rc<V>]) -> Result<(), String> {
    side_lid(k, c, args, "comp")
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::check::{elaborate, Ctx, Env, Globals, Kernel, V};
    use crate::interval::Formula;
    use crate::lexer::Lexer;

    fn run(src: &str) -> Vec<String> {
        let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        let mut out = Vec::new();
        for s in stmts {
            out.push(elaborate(&mut g, s, &mut goals).expect("checks"));
        }
        out
    }

    fn kernel(src: &str) -> Globals {
        let stmts = crate::tt::ProofParser::new().parse(Lexer::new(src)).expect("parses");
        let mut g = Globals::with_builtins();
        let mut goals = Vec::new();
        for s in stmts {
            elaborate(&mut g, s, &mut goals).expect("checks");
        }
        g
    }

    fn eval_nf(src: &str, term: &str) -> String {
        let g = kernel(src);
        let k = Kernel::new(&g);
        let t = crate::tt::TermParser::new()
            .parse(Lexer::new(term))
            .expect("parses");
        let (t_e, _) = k.infer(&Ctx::new(), &t).expect("infers");
        let v = k.eval(&Env::default(), &t_e);
        k.nf(&v)
    }

    const PRELUDE: &str = "\
axiom Nat : Type;
axiom zero : Nat;
axiom succ : Nat -> Nat;
axiom rec : forall A : Type. A -> (A -> A) -> Nat -> A;
rule rec ?A ?z ?s zero := z;
rule rec ?A ?z ?s (succ ?n) := s (rec A z s n);
let one : Nat := succ zero;
let two : Nat := succ one;
let three : Nat := succ two;
let refl : forall A : Type. forall a : A. a = a := \\A. \\a. \\i. a;
rule transp (\\i. Nat) ?phi ?x := x;
rule hcomp Nat i0 ?u ?x := x;
";

    #[test]
    fn transp_boundary_is_identity() {
        let src = "axiom Nat : Type; axiom f : Nat -> Nat; axiom p : Nat = Nat; \
             axiom q : exists n : Nat. Nat; \
             let tb : forall j : I. (Nat -> Nat) -> Nat -> Nat := \\j. \\f. transp (\\i. Nat -> Nat) j f; \
             let sb : forall j : I. (exists n : Nat. Nat) -> exists n : Nat. Nat := \\j. \\x. transp (\\i. exists n : Nat. Nat) j x; \
             let pb : forall j : I. Nat = Nat -> Nat = Nat := \\j. \\p. transp (\\i. Nat = Nat) j p;";
        assert_eq!(eval_nf(src, "tb i1 f"), "f");
        assert_eq!(eval_nf(src, "sb i1 q"), "q");
        assert_eq!(eval_nf(src, "pb i1 p"), "p");
    }

    #[test]
    fn transp_pi_rule_computes() {
        let src = format!(
            "{PRELUDE}let t : forall j : I. (Nat -> Nat) -> Nat -> Nat := \\j. \\f. transp (\\i. Nat -> Nat) j f;"
        );
        assert_eq!(eval_nf(&src, "t i1 succ zero"), "succ zero");
        // The Π rule transports the argument backwards and the codomain
        // forwards; at a constant line the whole thing is the identity.
        assert_eq!(eval_nf(&src, "t i0 succ zero"), "succ zero");
    }

    #[test]
    fn transp_sigma_rule_computes() {
        let src = format!(
            "{PRELUDE}axiom Bool : Type;\
             axiom true : Bool;\
             rule transp (\\i. Bool) ?phi ?x := x;\
             let s : forall j : I. (exists n : Nat. Bool) -> exists n : Nat. Bool := \
             \\j. \\p. transp (\\i. exists n : Nat. Bool) j p;"
        );
        assert_eq!(eval_nf(&src, "s i1 [two, true]"), "[ succ (succ zero), true ]");
        assert_eq!(eval_nf(&src, "s i0 [two, true]"), "[ succ (succ zero), true ]");
    }

    #[test]
    fn hcomp_lid_and_base() {
        let src = format!(
            "{PRELUDE}let h : forall j : I. Nat -> Nat := \\j. \\x. hcomp Nat j (\\i. \\o. two) two;"
        );
        assert_eq!(eval_nf(&src, "h i1 two"), "succ (succ zero)");
        assert_eq!(eval_nf(&src, "h i0 two"), "succ (succ zero)");
    }

    #[test]
    fn hcomp_pi_rule_computes() {
        let src = format!("{PRELUDE}");
        assert_eq!(
            eval_nf(&src, "hcomp (Nat -> Nat) i1 (\\i. \\o. succ) succ two"),
            "succ (succ (succ zero))"
        );
    }

    #[test]
    fn hfill_boundaries() {
        let src = format!(
            "{PRELUDE}axiom p : one = two;\
             let f : forall j : I. Nat := \\j. hfill Nat j (\\i. \\o. p i) one i1;"
        );
        assert_eq!(eval_nf(&src, "f i1"), "succ (succ zero)");
        assert_eq!(eval_nf(&src, "f i0"), "succ zero");
    }

    #[test]
    fn comp_reduces() {
        let src = format!("{PRELUDE}");
        assert_eq!(
            eval_nf(&src, "comp (\\i. Nat) i1 (\\i. \\o. two) two"),
            "succ (succ zero)"
        );
        assert_eq!(
            eval_nf(&src, "comp (\\i. Nat) i0 (\\i. \\o. two) two"),
            "succ (succ zero)"
        );
    }

    #[test]
    fn lambda_pattern_binds_the_line() {
        let src = "\
axiom Nat : Type;
axiom foo : (I -> Type) -> Type;
rule foo (\\i. ?A) := A;
";
        assert_eq!(eval_nf(src, "foo (\\i. Nat)"), "Nat");
    }

    #[test]
    fn plain_hole_in_lambda_pattern_fails_occurs_check() {
        let src = "\
axiom Nat : Type;
axiom F : I -> Type;
axiom foo : (I -> Type) -> Type;
rule foo (\\i. ?x) := x;
";
        // `\i. F i` matches only if the body does not mention the rigid; it
        // does, so the rule must not fire.
        assert_eq!(eval_nf(src, "foo (\\i. F i)"), "foo (\\ i . F i)");
        assert_eq!(eval_nf(src, "foo (\\i. Nat)"), "Nat");
    }

    #[test]
    fn unification_solves_w_rule() {
        let src = "\
axiom Nat : Type;
axiom zero : Nat;
axiom succ : Nat -> Nat;
axiom Bool : Type;
axiom true : Bool;
axiom Void : Type;
axiom absurd : forall A : Type. Void -> A;
axiom W : forall A : Type. forall B : A -> Type. Type;
axiom sup : forall A : Type. forall B : A -> Type.
            forall a : A. (B a -> W A B) -> W A B;
axiom label : forall A : Type. forall B : A -> Type. W A B -> A;
rule label ?A ?B (sup ?A ?B ?a ?g) := a;
rule transp (\\i. Bool) ?phi ?x := x;
rule transp (\\i. Void) ?phi ?x := x;
rule transp (\\i. W (?A i) (?B i)) ?phi (sup ?A0 ?B0 ?a ?g) :=
    sup (A i1) (B i1)
        (transp A phi a)
        (\\b. transp (\\i. W (A i) (B i)) phi
               (g (transp (\\j. B (neg j) (transp (\\k. A (min (neg j) k)) (max phi j) a)) phi b)));
rule hcomp (W ?A ?B) i0 ?u ?x := x;
let refl : forall A : Type. forall a : A. a = a := \\A. \\a. \\i. a;
let coerce : forall A : Type. forall B : Type. A = B -> A -> B :=
    \\A. \\B. \\p. \\a. transp (\\i. p i) i0 a;
let leaf : W Bool (\\b. Void) := sup Bool (\\b. Void) true (\\v. absurd (W Bool (\\b. Void)) v);
";
        // The transp rule fires on the constant line, producing a `sup`
        // again, which `label` reduces.
        assert_eq!(
            eval_nf(
                src,
                "label Bool (\\b. Void) (coerce (W Bool (\\b. Void)) (W Bool (\\b. Void)) (refl Type (W Bool (\\b. Void))) leaf)"
            ),
            "true"
        );
    }
}
