use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

use crate::check::{Kernel, V};

pub type Clause = Vec<Lit>;

/// A clause is satisfiable iff no atom key occurs with both polarities.
pub fn clause_satisfiable(cl: &[Lit]) -> bool {
    cl.iter()
        .all(|l| !cl.iter().any(|m| m.key == l.key && m.neg != l.neg))
}

pub fn clause_subst(cl: &[Lit]) -> Vec<(String, bool)> {
    cl.iter()
        .filter(|l| match &*l.atom {
            V::Neutral { spine, .. } => spine.is_empty(),
            _ => false,
        })
        .map(|l| (l.key.clone(), !l.neg))
        .collect()
}

#[derive(Clone)]
pub struct Lit {
    pub atom: Rc<V>,
    pub key: String,
    pub neg: bool,
}

#[derive(Clone)]
pub struct Formula {
    pub clauses: Vec<Vec<Lit>>,
}

impl Formula {
    pub fn zero() -> Formula {
        Formula { clauses: Vec::new() }
    }

    pub fn one() -> Formula {
        Formula { clauses: vec![Vec::new()] }
    }

    pub fn atom(k: &Kernel, v: Rc<V>) -> Formula {
        let key = k.key_of(&v);
        Formula { clauses: vec![vec![Lit { atom: v, key, neg: false }]] }
    }

    pub fn from_clauses(clauses: Vec<Vec<Lit>>) -> Formula {
        Formula::normalize(clauses)
    }

    pub fn is_zero(&self) -> bool {
        self.clauses.is_empty()
    }

    pub fn is_one(&self) -> bool {
        self.clauses.len() == 1 && self.clauses[0].is_empty()
    }

    pub fn neg(&self) -> Formula {
        let mut result = Formula::one();
        for clause in &self.clauses {
            let mut negated = Formula::zero();
            for lit in clause {
                let flipped = Lit {
                    atom: lit.atom.clone(),
                    key: lit.key.clone(),
                    neg: !lit.neg,
                };
                negated = negated.max(&Formula { clauses: vec![vec![flipped]] });
            }
            result = result.min(&negated);
        }
        result
    }

    pub fn min(&self, other: &Formula) -> Formula {
        let mut clauses = Vec::new();
        for a in &self.clauses {
            for b in &other.clauses {
                let mut c = a.clone();
                c.extend(b.iter().cloned());
                clauses.push(c);
            }
        }
        Formula::normalize(clauses)
    }

    pub fn max(&self, other: &Formula) -> Formula {
        let mut clauses = self.clauses.clone();
        clauses.extend(other.clauses.iter().cloned());
        Formula::normalize(clauses)
    }

    pub fn forall_atom(&self, key: &str) -> Formula {
        Formula::normalize(
            self.clauses
                .iter()
                .filter(|cl| cl.iter().all(|l| l.key != key))
                .cloned()
                .collect(),
        )
    }

    pub fn satisfiable_clauses(&self) -> Vec<Clause> {
        self.clauses
            .iter()
            .filter(|cl| clause_satisfiable(cl))
            .cloned()
            .collect()
    }

    pub fn assign(&self, map: &HashMap<String, bool>) -> Formula {
        let mut out = Vec::new();
        for clause in &self.clauses {
            let mut rest = Vec::new();
            let mut dead = false;
            for lit in clause {
                match map.get(&lit.key) {
                    Some(&b) => {
                        if b == lit.neg {
                            dead = true;
                            break;
                        }
                    }
                    None => rest.push(lit.clone()),
                }
            }
            if !dead {
                out.push(rest);
            }
        }
        Formula::normalize(out)
    }

    fn normalize(clauses: Vec<Vec<Lit>>) -> Formula {
        let mut cs: Vec<Vec<Lit>> = clauses
            .into_iter()
            .map(|mut c| {
                c.sort_by(|x, y| (&x.key, x.neg).cmp(&(&y.key, y.neg)));
                c.dedup_by(|a, b| lit_eq(a, b));
                c
            })
            .collect();
        cs.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| cmp_clauses(a, b)));
        cs.dedup_by(|a, b| clause_eq(a, b));
        let mut kept: Vec<Vec<Lit>> = Vec::new();
        for c in cs {
            if !kept.iter().any(|d| d.len() < c.len() && is_subset(d, &c)) {
                kept.push(c);
            }
        }
        kept.sort_by(|a, b| cmp_clauses(a, b));
        Formula { clauses: kept }
    }
}

fn lit_eq(a: &Lit, b: &Lit) -> bool {
    a.key == b.key && a.neg == b.neg
}

fn clause_eq(a: &[Lit], b: &[Lit]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| lit_eq(x, y))
}

fn is_subset(a: &[Lit], b: &[Lit]) -> bool {
    a.iter().all(|x| b.iter().any(|y| lit_eq(x, y)))
}

fn cmp_clauses(a: &[Lit], b: &[Lit]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let ord = (&x.key, x.neg).cmp(&(&y.key, y.neg));
        if ord != Ordering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lit(key: &str, neg: bool) -> Lit {
        Lit { atom: Rc::new(V::Type), key: key.to_string(), neg }
    }

    fn f(clauses: Vec<Vec<Lit>>) -> Formula {
        Formula::from_clauses(clauses)
    }

    fn sig(x: &Formula) -> String {
        let mut s = String::new();
        for (i, c) in x.clauses.iter().enumerate() {
            if i > 0 {
                s.push_str(" | ");
            }
            if c.is_empty() {
                s.push_str("1");
            }
            for (j, l) in c.iter().enumerate() {
                if j > 0 {
                    s.push_str(" & ");
                }
                if l.neg {
                    s.push('~');
                }
                s.push_str(&l.key);
            }
        }
        s
    }

    fn a() -> Formula {
        f(vec![vec![lit("a", false)]])
    }

    fn b() -> Formula {
        f(vec![vec![lit("b", false)]])
    }

    fn c() -> Formula {
        f(vec![vec![lit("c", false)]])
    }

    #[test]
    fn units() {
        assert_eq!(sig(&a().min(&Formula::one())), sig(&a()));
        assert_eq!(sig(&a().max(&Formula::zero())), sig(&a()));
        assert_eq!(sig(&a().min(&Formula::zero())), sig(&Formula::zero()));
        assert_eq!(sig(&a().max(&Formula::one())), sig(&Formula::one()));
        assert_eq!(sig(&Formula::zero().neg()), sig(&Formula::one()));
        assert_eq!(sig(&Formula::one().neg()), sig(&Formula::zero()));
    }

    #[test]
    fn double_negation() {
        assert_eq!(sig(&a().neg().neg()), sig(&a()));
    }

    #[test]
    fn de_morgan() {
        assert_eq!(sig(&a().min(&b()).neg()), sig(&a().neg().max(&b().neg())));
        assert_eq!(sig(&a().max(&b()).neg()), sig(&a().neg().min(&b().neg())));
    }

    #[test]
    fn commutativity_associativity_idempotence() {
        assert_eq!(sig(&a().min(&b())), sig(&b().min(&a())));
        assert_eq!(sig(&a().max(&b())), sig(&b().max(&a())));
        assert_eq!(
            sig(&a().min(&b()).min(&c())),
            sig(&a().min(&b().min(&c())))
        );
        assert_eq!(
            sig(&a().max(&b()).max(&c())),
            sig(&a().max(&b().max(&c())))
        );
        assert_eq!(sig(&a().min(&a())), sig(&a()));
        assert_eq!(sig(&a().max(&a())), sig(&a()));
    }

    #[test]
    fn distributivity() {
        assert_eq!(
            sig(&a().min(&b().max(&c()))),
            sig(&a().min(&b()).max(&a().min(&c())))
        );
        assert_eq!(
            sig(&a().max(&b().min(&c()))),
            sig(&a().max(&b()).min(&a().max(&c())))
        );
    }

    #[test]
    fn absorption() {
        assert_eq!(sig(&a().max(&a().min(&b()))), sig(&a()));
        assert_eq!(sig(&a().min(&a().max(&b()))), sig(&a()));
    }

    #[test]
    #[test]
    fn clause_satisfiability() {
        assert!(clause_satisfiable(&[]));
        assert!(clause_satisfiable(&[lit("a", false), lit("b", true)]));
        assert!(!clause_satisfiable(&[lit("a", false), lit("a", true)]));
    }

    #[test]
    fn assign_by_key() {
        let mut yes = HashMap::new();
        yes.insert("a".to_string(), true);
        let mut no = HashMap::new();
        no.insert("a".to_string(), false);
        assert!(a().assign(&yes).is_one());
        assert!(a().assign(&no).is_zero());
        assert!(a().neg().assign(&no).is_one());
        assert!(a().neg().assign(&yes).is_zero());
        let mut other = HashMap::new();
        other.insert("b".to_string(), true);
        assert_eq!(sig(&a().assign(&other)), "a");
        let excluded = f(vec![vec![lit("a", false)], vec![lit("a", true)]]);
        assert!(excluded.assign(&no).is_one());
        assert!(excluded.assign(&yes).is_one());
        let mut empty: HashMap<String, bool> = HashMap::new();
        assert_eq!(sig(&excluded.assign(&empty)), "a | ~a");
        assert!(Formula::zero().assign(&yes).is_zero());
    }

    #[test]
    fn forall_atom_drops_clauses_mentioning_the_atom() {
        let i = || f(vec![vec![lit("i", false)]]);
        let j = || f(vec![vec![lit("j", false)]]);
        let k = || f(vec![vec![lit("k", false)]]);
        assert!(i().neg().max(&i()).forall_atom("i").is_zero());
        assert_eq!(sig(&j().max(&i().min(&k())).forall_atom("i")), "j");
        assert!(Formula::one().forall_atom("i").is_one());
        assert!(Formula::zero().forall_atom("i").is_zero());
    }

    #[test]
    fn de_morgan_conjunction_is_not_zero() {
        assert!(!a().min(&a().neg()).is_zero());
        assert!(!a().max(&a().neg()).is_one());
        assert_eq!(sig(&a().min(&a().neg())), "a & ~a");
        assert_eq!(sig(&a().max(&a().neg())), "a | ~a");
    }

    #[test]
    fn canonical_forms() {
        assert_eq!(
            sig(&f(vec![vec![lit("a", false)], vec![lit("a", false)]])),
            sig(&a())
        );
        assert_eq!(
            sig(&f(vec![vec![lit("a", false), lit("a", false)]])),
            sig(&a())
        );
        assert_eq!(
            sig(&f(vec![vec![lit("a", false), lit("a", true)]])),
            sig(&f(vec![vec![lit("a", true), lit("a", false)]]))
        );
        assert_eq!(
            sig(&f(vec![vec![lit("a", false)], vec![lit("a", false), lit("b", false)]])),
            sig(&a())
        );
    }
}
