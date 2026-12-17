# Pure Type Systems

An extended overview of Pure Type Systems (PTSs): definition, standard
examples, metatheory, known failures, variants, extensions, and what all of
it means for tt. It is a companion to `docs/universes.md`. That document is
about *what tt should do*; this one is the background theory.

Notation: `*` and `□` are the usual sort names ("types" and "kinds").
`Πx:A. B` is the dependent product, which tt writes `forall x : A. B`.
`A → B` abbreviates `Πx:A. B` when `x` does not occur in `B`. `=β` is
β-convertibility, and `M[x := N]` is capture-avoiding substitution.

---

## Contents

1. Motivation and history
2. The definition
3. Reading a specification
4. A worked derivation
5. The λ-cube
6. Beyond the cube: famous PTSs
7. Classes of PTSs
8. Metatheory: what holds for every PTS
9. Metatheory: what depends on the specification
10. Inconsistency: λ*, λU, λU⁻ and Girard's paradox
11. Propositions as types: the logic cube
12. PTS morphisms
13. Type checking algorithms
14. Variants of the definition
15. Things a PTS cannot express, and the usual extensions
16. Embedding PTSs in λΠ-modulo (and in tt today)
17. PTS design patterns
18. tt as a PTS
19. Open problems
20. Glossary
21. References

---

## 1. Motivation and history

By the late 1980s there was a zoo of typed λ-calculi: Church's simply typed
λ-calculus (1940), Girard's System F and Fω (1972), Reynolds' polymorphic
λ-calculus (1974, found independently), de Bruijn's AUTOMATH languages
(1967 onward), Martin-Löf's type theories (1971 onward), the Edinburgh
Logical Framework LF (Harper, Honsell, Plotkin 1987), and Coquand and Huet's
Calculus of Constructions (1985–88). Each had its own syntax, its own
typing rules and its own metatheory proofs.

**Pure Type Systems** give a single framework for many of them:

- **one syntax** for terms, types, kinds, … (they are all just terms);
- **one set of typing rules**;
- a **specification** `(S, A, R)` that picks out the particular system.

The idea comes from Berardi (1988) and Terlouw (1989). Barendregt
popularized it as *Generalized Type Systems* (1991) and then *Pure Type
Systems* in his handbook chapter *Lambda Calculi with Types* (1992), which
remains the standard reference. "Pure" means there is nothing but
λ-abstraction, application, products and sorts: no base types, no
inductive types, no Σ, no equality types.

The payoff is that a property is proved **once, for all PTSs**, or once for
a class (e.g. "all functional PTSs"). The specification-dependent parts,
mainly normalization, are isolated.

---

## 2. The definition

### 2.1 Specifications

A PTS is given by a triple `(S, A, R)`:

- `S` is a set of **sorts** (constants such as `*`, `□`, `Prop`, `Type₀`);
- `A ⊆ S × S` is a set of **axioms**. `(s₁, s₂) ∈ A` is written `s₁ : s₂`;
- `R ⊆ S × S × S` is a set of **rules**. The pair `(s₁, s₂)` abbreviates the
  rule `(s₁, s₂, s₂)`.

### 2.2 Pseudo-terms

```
T ::= s            sort         (s ∈ S)
    | x            variable
    | T T          application
    | λx:T. T      abstraction
    | Πx:T. T      product
```

There is **no syntactic distinction** between terms, types and kinds.
Whether `M` is a "term" or a "type" is a consequence of typing, not of
grammar.

### 2.3 Reduction and conversion

β-reduction is the compatible closure of

```
(λx:A. M) N  →β  M[x := N]
```

and `=β` is its reflexive, symmetric, transitive closure. Conversion is
defined on **pseudo-terms**, i.e. untyped. That is a deliberate
simplification (see §14.3).

### 2.4 Contexts

```
Γ ::= ·  |  Γ, x:A
```

with each variable declared at most once.

### 2.5 Typing rules

```
(axiom)        ─────────────                       (s₁ : s₂) ∈ A
                · ⊢ s₁ : s₂

               Γ ⊢ A : s
(start)        ─────────────────                   x ∉ Γ
               Γ, x:A ⊢ x : A

               Γ ⊢ M : B      Γ ⊢ A : s
(weakening)    ─────────────────────────           x ∉ Γ
               Γ, x:A ⊢ M : B

               Γ ⊢ A : s₁      Γ, x:A ⊢ B : s₂
(product)      ─────────────────────────────────   (s₁, s₂, s₃) ∈ R
               Γ ⊢ Πx:A. B : s₃

               Γ ⊢ F : Πx:A. B      Γ ⊢ N : A
(application)  ───────────────────────────────
               Γ ⊢ F N : B[x := N]

               Γ, x:A ⊢ M : B      Γ ⊢ Πx:A. B : s
(abstraction)  ─────────────────────────────────────
               Γ ⊢ λx:A. M : Πx:A. B

               Γ ⊢ M : A      Γ ⊢ B : s      A =β B
(conversion)   ─────────────────────────────────────
               Γ ⊢ M : B
```

That is the whole system. Every PTS uses exactly these seven rules. Only
`A` (in *axiom*) and `R` (in *product*) mention the specification.

Some remarks:

- The *start* and *weakening* rules are the only way to use the context.
  Weakening is a rule rather than an admissible property because the start
  rule only types the **last** variable.
- The side condition `Γ ⊢ Πx:A. B : s` in *abstraction* matters. It rules
  out abstractions whose type would be ill-formed (§5.4, top sorts).
- The side condition `Γ ⊢ B : s` in *conversion* ensures that you only
  convert to well-formed types. `B` could otherwise be arbitrary garbage
  convertible to `A`.

### 2.6 Legal terms

`M` is **legal** if `Γ ⊢ M : A` or `Γ ⊢ A : M` for some `Γ`, `A`. A context
`Γ` is **legal** if `Γ ⊢ M : A` for some `M`, `A`.

---

## 3. Reading a specification

Each component answers one question.

**Axioms: "what is the type of a sort?"** `* : □` says `*` is a
well-formed type whose elements are types. A sort with no axiom (like `□` in
the cube) is a **top sort**. It can be the type of something, but it is
not itself typable.

**Rules: "which dependencies are allowed, and where do they land?"** A rule
`(s₁, s₂, s₃)` says: *if the domain lives in `s₁` and the codomain lives in
`s₂`, then the product is allowed and lives in `s₃`.* Equivalently, it
licenses λ-terms whose **argument** is classified by `s₁` and whose
**result** is classified by `s₂`:

| Rule (cube notation) | Argument | Result | Allows |
|---|---|---|---|
| `(*, *)` | a term | a term | ordinary functions `A → B` |
| `(□, *)` | a type | a term | polymorphism `Πα:*. α → α` |
| `(□, □)` | a type | a type | type operators `λα:*. α → α : * → *` |
| `(*, □)` | a term | a type | dependent types `Vec : Nat → *` |

**Impredicativity** is visible directly. A rule `(s₁, s₂, s₂)` where `s₁` is
"above" `s₂` (e.g. `(□, *)` with `* : □`) means a product quantifying over a
bigger universe still lands in the smaller one.

**Predicativity** typically looks like `(Typeᵢ, Typeⱼ, Type_max(i,j))`: the
product lands at least as high as both parts.

---

## 4. A worked derivation

In λ2 (System F, §5) we have `S = {*, □}`, `A = {* : □}`,
`R = {(*, *), (□, *)}`. Derive the type of polymorphic identity:

```
1.  ⊢ * : □                                  (axiom)
2.  α:* ⊢ α : *                              (start, 1)
3.  α:*, x:α ⊢ x : α                         (start, 2)
4.  α:*, x:α ⊢ α : *                         (weakening, 2, 2)
5.  α:* ⊢ α → α : *                          (product (*,*), 2, 4)
6.  α:* ⊢ λx:α. x : α → α                    (abstraction, 3, 5)
7.  ⊢ Πα:*. α → α : *                        (product (□,*), 1, 5)
8.  ⊢ λα:*. λx:α. x : Πα:*. α → α            (abstraction, 6, 7)
```

Step 7 is the only one needing `(□, *)`. In λ→ the derivation fails
exactly there. Step 7 is also where impredicativity shows: the product
quantifies over all of `*` and is itself in `*`. That is what lets
`(λα:*. λx:α. x) (Πα:*. α → α)` typecheck.

---

## 5. The λ-cube

### 5.1 The eight systems

Fix `S = {*, □}` and `A = {* : □}`. Always include `(*, *)` and add any
subset of the three other rules:

| System | Rules | Better known as |
|---|---|---|
| λ→   | `(*,*)` | simply typed λ-calculus (Church 1940) |
| λ2   | `(*,*) (□,*)` | System F (Girard 1972, Reynolds 1974) |
| λω̲   | `(*,*) (□,□)` | "weak λω": type operators, no polymorphism |
| λω   | `(*,*) (□,*) (□,□)` | System Fω (Girard 1972) |
| λP   | `(*,*) (*,□)` | LF (Harper–Honsell–Plotkin); close to AUT-QE |
| λP2  | `(*,*) (□,*) (*,□)` | dependent types + polymorphism |
| λPω̲  | `(*,*) (*,□) (□,□)` | dependent types + type operators |
| λC   | all four | Calculus of Constructions (Coquand–Huet) |

### 5.2 The picture

```
            λω ──────────────── λC
           ╱│                  ╱│
          ╱ │                 ╱ │
        λ2 ──────────────── λP2 │
         │  │                │  │
         │  λω̲ ──────────────│─ λPω̲
         │ ╱                 │ ╱
         │╱                  │╱
        λ→ ──────────────── λP

   →  (left to right):   (*, □)   dependent types
   ↑  (bottom to top):   (□, *)   polymorphism
   ↗  (front to back):   (□, □)   type operators
```

Every edge is an inclusion. A derivation in a lower system is a derivation
in any system above it.

### 5.3 Examples along each axis

- **(□, *)**, polymorphism: `Πα:*. α → α`, Church numerals
  `Nat := Πα:*. (α → α) → α → α`, impredicative encodings of `∧`, `∨`, `⊥`.
- **(□, □)**, type operators: `λα:*. α → α : * → *`, and higher-order ones
  like `λf:* → *. λα:*. f (f α) : (* → *) → * → *`.
- **(*, □)**, dependent types: `P : A → *` (a predicate on `A`),
  `Vec : Nat → *`, and products `Πx:A. P x` (which need `(*, *)` once
  `P x : *`).

### 5.4 Top sorts bite: `λx:*. *` is ill-typed in λC

`□` has no type in the cube. Consider `λx:*. *`. The body `*` has type `□`,
so the abstraction would have type `Πx:*. □`. The abstraction rule requires
`⊢ Πx:*. □ : s`, which requires `□` to have a type, and it doesn't. So
**`λx:*. *` is not typable in any cube system**, even λC. Constant families
of *types* (`λx:*. Nat`) are fine. A constant family of *the universe
itself* is not.

This matters for tt: `Maybe` in `example.tt` uses `\c : Bool. Type`. Under a
PTS with `Type : Type2` and `Type2` a top sort, that term is ill-typed. You
need `Type2 : Type3`, or an explicit rule, or a different formulation (§18).

### 5.5 Normalization of the cube

All eight systems are strongly normalizing. λ→ is classic. λ2 and λω are
Girard's (reducibility candidates). λC is Coquand's, and Geuvers–Nederhof
give a modular proof via a translation into λω. Consequently all eight are
logically consistent (§9.2) and have decidable type checking (§13).

### 5.6 Expressiveness (numeric functions)

With Church numerals:

- **λ→**: exactly the **extended polynomials**, i.e. built from 0, 1, +, ×
  and a test for zero (Schwichtenberg 1976; Statman).
- **λ2**: exactly the functions **provably total in second-order arithmetic**
  (Girard).
- **λω**: those provably total in **higher-order arithmetic**.
- Adding dependent types (moving right in the cube) adds *logical*
  expressiveness, i.e. predicates on terms. It doesn't by itself add more
  definable numeric functions.

---

## 6. Beyond the cube: famous PTSs

### 6.1 λHOL: higher-order logic

```
S = {*, □, △}
A = {* : □,  □ : △}
R = {(*, *), (□, *), (□, □)}
```

This is Church's higher-order logic as a PTS. `*` holds propositions, `□`
holds "domains" (`* → *`, `ι`, …), and `△` makes `□` typable so that
variables over domains can be declared. It is strongly normalizing and
consistent.

### 6.2 λU⁻ and λU: Girard's systems

```
λU⁻ = λHOL + (△, □)
λU  = λU⁻  + (△, *)
```

`(△, □)` adds polymorphism over domains at the domain level, i.e. a
*second* impredicative layer. Both are **inconsistent**: Girard showed λU
inconsistent (1972), and Coquand (1994) and Hurkens (1995) showed the same
for λU⁻ (§10).

### 6.3 λ*: Type : Type

```
S = {*}
A = {* : *}
R = {(*, *)}
```

This is Martin-Löf's 1971 system (and tt today, ignoring tt's extensions).
It is functional and full, and maximally simple. It is **inconsistent**,
because λU maps into it (§12), and it is **not normalizing**.

It is still a perfectly good *programming language*: subject reduction
holds, so it is type-safe in the operational sense (Cardelli, "A
Polymorphic λ-calculus with Type:Type", 1986).

### 6.4 CCω: the Calculus of Constructions with universes

The non-cumulative core of Luo's ECC and of Coq's kernel:

```
S = {Prop} ∪ {Typeᵢ | i ∈ ℕ}
A = {Prop : Type₀} ∪ {Typeᵢ : Typeᵢ₊₁}
R = {(s, Prop, Prop)       | s ∈ S}               -- Prop is impredicative
  ∪ {(Prop, Typeᵢ, Typeᵢ)  | i ∈ ℕ}
  ∪ {(Typeᵢ, Typeⱼ, Type_max(i,j)) | i, j ∈ ℕ}   -- Type is predicative
```

It is functional, full, strongly normalizing and consistent. There is no
top sort: every sort has a type. That is why `λx:Prop. Prop` *is* typable
here (its type is `Prop → Type₀`, which lives in `Type₁` via
`(Type₀, Type₁, Type₁)`), unlike `λx:*. *` in λC.

### 6.5 A predicative hierarchy

Drop `Prop` from CCω:

```
S = {Typeᵢ | i ∈ ℕ},  A = {Typeᵢ : Typeᵢ₊₁},  R = {(Typeᵢ, Typeⱼ, Type_max(i,j))}
```

This is the Π-and-universes fragment of predicative Martin-Löf type theory
(without Σ, `Id`, `W` or inductives, which are not PTS features; see §15).

### 6.6 Finite truncations

`{Type₀, Type₁, Type₂}` with `Type₀ : Type₁ : Type₂` and `Type₂` a top sort
is a legitimate PTS. Use it when you know a fixed number of levels suffices.
Be aware of the top-sort issue (§5.4) at the last level.

### 6.7 Separating data from proofs

Sorts `Set` and `Prop`, both typed by `Type`, with rules that let proofs
depend on data (`(Set, Prop)`) but not data on proofs (no `(Prop, Set)`).
This is the PTS shadow of Coq's `Prop`/`Set` distinction, which makes
**program extraction** possible: proofs can be erased because nothing
computationally relevant depends on them. Barendregt's "logic cube" systems
(λPROP, λPRED, …) use the same idea with separate sorts for sets and
propositions.

---

## 7. Classes of PTSs

**Functional** (also called *singly sorted*):

- `s : s₁` and `s : s₂` imply `s₁ = s₂`;
- `(s₁, s₂, s₃)` and `(s₁, s₂, s₃')` imply `s₃ = s₃'`.

So `A` and `R` are partial functions. This gives **uniqueness of types**
(§9.1). All the systems above are functional. A non-functional example
is a sort with two different types (`Prop : Type₀` and `Prop : Type₁`
*without* cumulativity). That is how people sometimes approximate
cumulativity, at the cost of unique types.

**Injective**: functional, plus

- `s₁ : s` and `s₂ : s` imply `s₁ = s₂`;
- `(s₁, s₂, s₃)` and `(s₁, s₂', s₃)` imply `s₂ = s₂'`.

This lets you recover the sorts of the components from the sort of a
product. Barthe (1999) uses it to give type checking algorithms that need
less information than the standard ones.

**Full**: for all `s₁, s₂` there is an `s₃` with `(s₁, s₂, s₃) ∈ R`. Every
product of well-sorted pieces is allowed (λC, CCω, λ*).

**Semi-full**: if `(s₁, s₂, s₃) ∈ R` for some `s₂`, then for every `s₂'` there
is an `s₃'` with `(s₁, s₂', s₃') ∈ R`. Once a domain sort is allowed at all,
it is allowed with any codomain sort. This is used by type checking
algorithms (§13). The cube systems λω̲ and λP2, for instance, are not
semi-full.

**Logical vs. computational sorts.** This is an informal distinction (some
authors formalize it). A sort is "logical" if its inhabitants are
propositions, which is relevant for consistency and for proof irrelevance.

**Finite / decidable specification.** For type checking you need at
least decidable membership in `S`, `A` and `R`. For CCω this is trivial
arithmetic.

---

## 8. Metatheory: what holds for every PTS

These hold **regardless of the specification**.

**Church–Rosser (confluence)** for β on pseudo-terms: if `M =β N` then
`M ↠β P ↞β N` for some `P`. Since conversion is untyped, this is just
confluence of β on an untyped syntax with annotations.

**Free variable lemma.** If `x₁:A₁, …, xₙ:Aₙ ⊢ M : B`, then the `xᵢ` are
distinct, and `FV(M) ∪ FV(B)` is contained in `{x₁, …, xₙ}`. Each `Aᵢ` only
mentions earlier variables.

**Substitution.** If `Γ, x:A, Δ ⊢ M : B` and `Γ ⊢ N : A`, then
`Γ, Δ[x:=N] ⊢ M[x:=N] : B[x:=N]`.

**Thinning.** If `Γ ⊢ M : B`, `Γ ⊆ Γ'` and `Γ'` is legal, then `Γ' ⊢ M : B`.

**Generation (inversion).** If a term is typable, its immediate subterms
are typable in a way that is determined by its shape. For example:

- if `Γ ⊢ Πx:A. B : C`, then for some `(s₁, s₂, s₃) ∈ R`:
  `Γ ⊢ A : s₁`, `Γ, x:A ⊢ B : s₂`, and `C =β s₃`;
- if `Γ ⊢ λx:A. M : C`, then for some `s, B`:
  `Γ ⊢ Πx:A. B : s`, `Γ, x:A ⊢ M : B`, and `C =β Πx:A. B`;
- if `Γ ⊢ F N : C`, then for some `A, B`:
  `Γ ⊢ F : Πx:A. B`, `Γ ⊢ N : A`, and `C =β B[x:=N]`;
- if `Γ ⊢ s : C`, then `C =β s'` for some `(s : s') ∈ A`;
- if `Γ ⊢ x : C`, then `x:A ∈ Γ` with `C =β A`.

**Correctness of types.** If `Γ ⊢ M : A`, then either `A ∈ S` or
`Γ ⊢ A : s` for some `s ∈ S`. Types are themselves well-typed, unless they
are (top) sorts.

**Subject reduction.** If `Γ ⊢ M : A` and `M →β M'`, then `Γ ⊢ M' : A`.
This holds for *every* PTS, including the inconsistent ones, so all PTSs
are type-safe in the operational sense.

**Strengthening** (van Benthem Jutting 1993). If `Γ, x:A, Δ ⊢ M : B` and
`x ∉ FV(Δ, M, B)`, then `Γ, Δ ⊢ M : B`. This is surprisingly hard to prove
in general, because the derivation may pass through types mentioning `x`.

**Product cancellation (Π-injectivity).** `Πx:A. B =β Πx:A'. B'` implies
`A =β A'` and `B =β B'`. This follows from Church–Rosser on pseudo-terms. It
is easy here; in systems with typed equality it is a real theorem.

---

## 9. Metatheory: what depends on the specification

### 9.1 Uniqueness of types

For **functional** PTSs: `Γ ⊢ M : A` and `Γ ⊢ M : B` imply `A =β B`.
It fails in general. In a non-functional PTS a sort can have two
non-convertible types.

### 9.2 Normalization and consistency

**Strong normalization** (SN: every reduction sequence from a legal term
terminates) is the crucial specification-dependent property:

| Holds | Fails |
|---|---|
| all eight cube systems, λHOL, CCω, predicative hierarchies | λ*, λU, λU⁻ |

**Consistency.** In a PTS containing `(□, *)` (so `⊥ := Πα:*. α : *`), the
system is *logically consistent* if `⊥` has no closed inhabitant.

SN implies consistency. A closed normal inhabitant of `Πα:*. α` would have
to be `λα:*. M` with `α:* ⊢ M : α` and `M` normal. A normal term of
variable type in that context must be headed by a variable, the only one is
`α`, and `α` is not a function. Contradiction.

The converse fails in principle. Inconsistency (some inhabitant of `⊥`)
does not *by itself* mean that some term has no normal form. But for λU⁻ and
λ*, Girard's paradox does yield non-normalizing terms (§10).

### 9.3 Weak vs. strong normalization

**Barendregt–Geuvers–Klop conjecture**: every weakly normalizing PTS is
strongly normalizing. It is open in general. It is known for many specific
systems and some classes.

### 9.4 Decidability of type checking

Decidable when the PTS is **normalizing** and has a **decidable
specification**, plus a technical condition that makes the inference
algorithm complete (functional or semi-full suffices for the standard
algorithms; see §13). It fails without normalization: in λ* the
convertibility checks needed during type checking can diverge (Meyer and
Reinhold argued type checking is undecidable for λ*).

### 9.5 Expansion postponement

**Expansion postponement**: every derivation can be rearranged so that
conversion is only used in the *reducing* direction (`A ↠β B`), except at
the very end. This is what justifies algorithms that only ever reduce types
to weak head normal form. Poll (1998) proved it for normalizing PTSs. It
is open for arbitrary PTSs.

---

## 10. Inconsistency: λ*, λU, λU⁻ and Girard's paradox

### 10.1 The paradox

Girard (1972) adapted the **Burali-Forti paradox** (there is no set of all
ordinals) to System U. Coquand (1986) analyzed it, and Hurkens (1995) found
a much shorter version that already works in **λU⁻**. The key idea in
Hurkens' form is a **paradoxical universe** `U` with maps

```
τ : ℘(℘ U) → U        σ : U → ℘(℘ U)
```

such that `σ (τ X)` is "close enough" to `X`, where `℘ S := S → *`. That
makes `U` a retract of its own double power set, which Cantor's theorem
forbids. A diagonal argument (well-founded vs. non-well-founded elements)
then derives `⊥`.

`example.tt` contains Hurkens' construction, which checks under tt's current
`Type : Type`. It is the concrete regression test for any universe design.

### 10.2 Why two impredicative layers are fatal

In λU⁻ both `*` (via `(□, *)`) and `□` (via `(△, □)`) are impredicative.
Hurkens' universe is `U := ΠX:□. (℘℘X → X) → ℘℘X`. It quantifies over all
kinds `X : □` and, by `(△, □)`, is itself a kind, so `U` can be passed to
itself as `X`. That self-application is the step `σ s := s U (…)`.

In λC or λHOL, `X` can only range over `*`. Then `U := ΠX:*. (℘℘X → X) → ℘℘X`
is a *kind* (`℘℘X : □`, and `ΠX:*` lands in `□` by `(□, □)`), not a type.
So `U` cannot be instantiated for `X`, and the loop never closes.
**Rule of thumb: at most one impredicative universe in any chain `s₁ : s₂ : …`.**

### 10.3 Computational behaviour

Howe (1987), "The Computational Behaviour of Girard's Paradox", extracted
**looping combinators** from the paradox. These are terms that reproduce
themselves under reduction, which gives non-normalization in λ*. Whether λ*
has a genuine **fixed-point combinator** (`Y f =β f (Y f)` for all `f`) has
been a long-standing question. Looping combinators are the weaker property
that is known.

### 10.4 How the paradox spreads

Inconsistency propagates along PTS morphisms (§12): if `λU⁻` maps into a
system, that system is inconsistent. λU⁻ maps into λ* (collapse every
sort to `*`), so **λ* is inconsistent**.

---

## 11. Propositions as types: the logic cube

Berardi and Geuvers set up a **logic cube** of eight logics parallel to the
λ-cube, each with a propositions-as-types embedding:

| λ-cube | logic |
|---|---|
| λ→   | PROP: minimal implicational propositional logic |
| λ2   | PROP2: second-order propositional logic |
| λω̲   | PROPω̲: weak higher-order propositional logic |
| λω   | PROPω: higher-order propositional logic |
| λP   | PRED: (many-sorted) first-order predicate logic |
| λP2  | PRED2: second-order predicate logic |
| λPω̲  | PREDω̲: weak higher-order predicate logic |
| λC   | PREDω: higher-order predicate logic |

The embeddings are **sound**: provable formulas become inhabited types.
Whether they are also **complete** (conservative) depends on the corner.
Notably λC is **not conservative** over PREDω (Berardi; Geuvers). In λC
the same `*` holds both "sets" and "propositions", which lets proofs and
data mix in ways the logic forbids. Separating sorts for sets and
propositions (§6.7) restores conservativity in several corners.

In general, **reading a PTS as a logic**:

- a type `A : *` is a proposition, and `M : A` is a proof;
- `A → B` is implication, `Πx:D. P x` is universal quantification over `D`;
- `Πα:*. …` (needs `(□, *)`) is quantification over propositions, i.e.
  second-order logic;
- `⊥ := Πα:*. α`, `A ∧ B := Πα:*. (A → B → α) → α`, `∃x:D. P x := Πα:*. (Πx:D. P x → α) → α`.

---

## 12. PTS morphisms

A **morphism** from `(S, A, R)` to `(S', A', R')` is a map `f : S → S'` with

- `s₁ : s₂ ∈ A` ⟹ `f s₁ : f s₂ ∈ A'`;
- `(s₁, s₂, s₃) ∈ R` ⟹ `(f s₁, f s₂, f s₃) ∈ R'`.

Extending `f` homomorphically to terms and contexts preserves typing:
`Γ ⊢ M : A` implies `f Γ ⊢ f M : f A`. Uses:

- **Embeddings.** Cube inclusions are identity morphisms.
- **Collapsing.** `s ↦ *` maps every PTS into λ*. So λ* types everything any
  PTS types, and inherits every inconsistency (§10.4).
- **Transferring inconsistency.** If `T` is inconsistent and maps into
  `T'`, then `T'` is inconsistent.
- **Transferring normalization (the other direction).** If `T` maps into a
  strongly normalizing `T'` and the map reflects reduction (it does, since
  it only renames sorts), then `T` is SN.

Not every useful translation is a morphism. Geuvers and Nederhof's SN proof
for λC uses a *reduction-preserving translation* into λω that changes terms,
not just sorts.

---

## 13. Type checking algorithms

### 13.1 Why the official rules aren't an algorithm

- *Weakening* and *conversion* apply to any term, so the rules are not
  syntax-directed.
- *Conversion* needs a guess for the target type.
- *Abstraction* needs a guess for `s` in `Γ ⊢ Πx:A. B : s`.

### 13.2 Syntax-directed inference (Pollack; van Benthem Jutting, McKinna, Pollack)

The standard fix is to make weakening implicit (look variables up in `Γ`)
and to fold conversion into the rules, using **weak head normalization** to
expose sorts and products:

```
infer(Γ, s)          = s'                 where (s : s') ∈ A  (fail if s is a top sort)
infer(Γ, x)          = Γ(x)
infer(Γ, Πx:A. B)    = s₃                 where s₁ = whnf(infer(Γ, A)) ∈ S
                                                s₂ = whnf(infer(Γ,x:A, B)) ∈ S
                                                (s₁, s₂, s₃) ∈ R
infer(Γ, λx:A. M)    = Πx:A. B            where whnf(infer(Γ, A)) ∈ S
                                                B = infer(Γ,x:A, M)
                                                and Πx:A. B is itself typable (*)
infer(Γ, F N)        = B[x := N]          where whnf(infer(Γ, F)) = Πx:A. B
                                                infer(Γ, N) =β A
```

`(*)` is the delicate part. If `B` is a top sort (e.g. `M = *` in λC),
`Πx:A. B` is untypable and the abstraction must be rejected. For a
**functional** PTS the sort of `B` is unique, so the check is deterministic.
For non-functional or non-semi-full PTSs, completeness of this algorithm
needs extra care. That is where the "functional or semi-full" condition of
§9.4 comes from.

Correctness of the algorithm relies on uniqueness of types (functional),
correctness of types, Π-injectivity, and expansion postponement (§9.5).
Termination relies on normalization.

### 13.3 Bidirectional checking

Modern implementations, tt included, split typing into `infer` and `check`:

- `check(Γ, λx. M, Πx:A. B)` checks `M` against `B` with `x:A`. The binder
  needs **no domain annotation** (see domain-free PTSs, §14.4).
- `check(Γ, M, T)` falls back to `infer` followed by a conversion (or
  subtyping) test.
- Sorts are inferred by `infer` and must whnf to a sort.

For a functional PTS, a bidirectional checker is the standard algorithm
plus annotation elision. The only spec-dependent code is two partial
functions: `axiom : S ⇀ S` and `rule : S × S ⇀ S`.

### 13.4 Conversion checking in practice

Implementations rarely compute full normal forms. They use whnf plus
structural comparison, sharing, and normalization-by-evaluation (NbE) with
closures. tt evaluates to closure values and quotes back. That is NbE, so
conversion is "compare normal forms up to α", plus η on λ.

---

## 14. Variants of the definition

### 14.1 βη-conversion

Adding η (`λx:A. M x →η M`, `x ∉ FV(M)`) to the untyped conversion **breaks
Church–Rosser on pseudo-terms**. The classic counterexample (attributed to
Nederhof) is

```
λx:A. (λy:B. y) x   →η  λy:B. y
λx:A. (λy:B. y) x   →β  λx:A. x
```

These two terms differ in their domain annotations (`A` vs. `B`) when
`A ≢ B`. Church–Rosser *does* hold for legal terms, but proving that is
much harder (Geuvers' thesis, 1993). Practical consequence: **if
conversion should include η, either erase domain annotations before
comparing (Curry-style values, as tt does) or use typed conversion.**

### 14.2 Judgemental (typed) equality

Replace `A =β B` with a typed judgement `Γ ⊢ A = B : s` and its own rules.
This is closer to Martin-Löf's presentation and needed for type-directed
equality (η for unit, proof irrelevance). Adams (2006) proved typed and
untyped presentations equivalent for functional PTSs. Siles and Herbelin
(2012) extended this to **all** PTSs ("PTS conversion is always typable").

### 14.3 Why untyped conversion is normally used anyway

It is simpler, it gives Π-injectivity almost for free (§8), and for PTSs
the two presentations agree (§14.2). Switch to typed equality when you need
η for types other than functions, or proof irrelevance (see
`docs/universes.md` §6.3).

### 14.4 Domain-free PTSs

Barthe and Sørensen (2000) studied PTSs where λ has no domain annotation
(`λx. M`), i.e. Curry-style abstractions with Church-style products. Most
properties survive, though type checking needs bidirectionality or
annotations in places. tt's `\x. b` is essentially this.

### 14.5 PTSs with definitions

Severi and Poll (1994) added `let x : A := N in M` together with a
δ-reduction that unfolds definitions *from the context*, `Γ, x:A:=N`.
`let` is not the same as `(λx:A. M) N`: inside `M`, `x` is known to be
convertible to `N`. That can make `M` typable when the β-redex is not
(the type of `M` may only work after unfolding `x`). tt's `let` (both global
`let` and local `let … in`) has exactly this semantics.

### 14.6 Cumulative type systems (CTS)

Add a subtyping relation `≼` on sorts, extend it to types (covariant in
product codomains), and replace *conversion* with *subsumption*:
`Γ ⊢ M : A`, `A ≼ B` ⟹ `Γ ⊢ M : B`. Barras's thesis (1999) studies such
systems for Coq. Uniqueness of types becomes **principal types**: every
term has a smallest type. Assaf (2014) gave a variant with *explicit*
coercions that is closer to a PTS.

### 14.7 Other variations

- **Pure subtype systems** (Hutchins 2010) unify the typing and subtyping
  relations.
- **Explicit substitutions / de Bruijn indices**: same metatheory, different
  implementation. Proofs are mechanizable this way (e.g. Barras's Coq
  formalization of PTS metatheory, and Siles–Herbelin's).
- **Modal / graded PTSs**: sorts annotated with modes or quantities. This
  is research territory, related to QTT, but no longer "pure".

---

## 15. Things a PTS cannot express, and the usual extensions

PTSs are "pure": only Π. Everything else is an extension, and most
extensions reuse the PTS idea of **sort-indexed formation rules**.

| Feature | Formation rule pattern | Notes |
|---|---|---|
| **Σ-types** | rule set `Rσ ⊆ S³`: `A : s₁`, `B : s₂` ⟹ `Σx:A. B : s₃` | **must not** be impredicative with strong projections. `Σα:*. α : *` gives `* : *` back (Hurkens again). |
| **Identity types** | `a, b : A`, `A : s` ⟹ `Id A a b : s'` | the choice of `s'` determines UIP / univalence interactions. |
| **Inductive types** | per-definition: parameters, indices, constructors, eliminator | CIC (Coquand–Paulin) = CC + inductive families. Positivity, universe constraints and elimination restrictions are spec-dependent. |
| **W-types** | `A : s`, `B : A → s` ⟹ `W A B : s` | well-founded trees. tt has them as axioms. |
| **Cumulativity** | §14.6 | |
| **Universe polymorphism** | quantification over sort *variables* | not expressible inside a PTS, where sorts are constants. See `docs/universes.md` §5. |
| **Definitional proof irrelevance** | typed conversion + an irrelevant sort | §14.2; `SProp` (Gilbert, Cockx, Sozeau, Tabareau 2019). |

Two well-known PTS-plus systems:

- **ECC** (Luo 1990): CCω + strong Σ (predicative only) + cumulativity. The
  basis of Lego, and close to Coq without inductives.
- **CIC**: CCω + inductive families + (in Coq) cumulativity and universe
  polymorphism.

---

## 16. Embedding PTSs in λΠ-modulo (and in tt today)

Cousineau and Dowek (2007) showed that **every functional PTS embeds into
the λΠ-calculus modulo rewriting**. That system is LF (λP) plus user rewrite
rules, and it is the theory behind the Dedukti proof checker. The encoding
is **Tarski-style**:

- for each sort `s`: a type `U_s : Type` of *codes*, and a decoding
  `El_s : U_s → Type`;
- for each axiom `s₁ : s₂`: a code `ṡ₁ : U_s₂` and a rule `El_s₂ ṡ₁ ⟶ U_s₁`;
- for each rule `(s₁, s₂, s₃)`: a code former
  `π₁₂₃ : Πa:U_s₁. (El_s₁ a → U_s₂) → U_s₃` and a rule
  `El_s₃ (π₁₂₃ a b) ⟶ Πx:El_s₁ a. El_s₂ (b x)`.

Soundness was proved by Cousineau and Dowek. Conservativity (no new
theorems about the encoded system) was proved later by Assaf (2015), under
conditions.

tt has axioms, rewrite rules and dependent products, so **tt can already
host any functional PTS this way**. The following encoding of λC
typechecks with the current kernel, and it never uses `Type : Type`:
nothing quantifies over `Type`.

```
// Sorts: codes and decodings.
axiom U_star  : Type;
axiom El_star : U_star -> Type;
axiom U_box   : Type;
axiom El_box  : U_box -> Type;

// Axiom  * : □
axiom star : U_box;
rule  El_box star := U_star;

// The four rules of λC.
axiom pi_ss : forall a : U_star. (El_star a -> U_star) -> U_star;   // (*, *)
rule  El_star (pi_ss ?a ?b) := forall x : El_star a. El_star (b x);
axiom pi_bs : forall a : U_box.  (El_box a  -> U_star) -> U_star;   // (□, *)
rule  El_star (pi_bs ?a ?b) := forall x : El_box a.  El_star (b x);
axiom pi_sb : forall a : U_star. (El_star a -> U_box)  -> U_box;    // (*, □)
rule  El_box  (pi_sb ?a ?b) := forall x : El_star a. El_box (b x);
axiom pi_bb : forall a : U_box.  (El_box a  -> U_box)  -> U_box;    // (□, □)
rule  El_box  (pi_bb ?a ?b) := forall x : El_box a.  El_box (b x);

// Πα:*. α → α, and the identity applied to its own type (impredicativity).
let ID : U_star := pi_bs star (\A. pi_ss A (\x. A));
let id : El_star ID := \A. \x. x;
check id ID id : El_star ID;

// Leibniz equality: λA:*. λa b:A. ΠP:A → *. P a → P b
let Leq : forall A : U_star. El_star A -> El_star A -> U_star :=
    \A. \a. \b. pi_bs (pi_sb A (\z. star)) (\P. pi_ss (P a) (\h. P b));
let leq_refl : forall A : U_star. forall a : El_star A. El_star (Leq A a a) :=
    \A. \a. \P. \h. h;
```

This gives a **zero-kernel-change way to experiment with universe designs**:
encode the candidate PTS, port parts of `example.tt` to it, and see what
breaks. The price is verbosity (`El_star`, explicit code formers). Also,
consistency of the *encoding* is only as good as the trust you put in the
rewrite rules, which tt does not check.

---

## 17. PTS design patterns

Recipes, expressed as specifications.

**Impredicative proposition sort `P`.** Add `(s, P, P)` for every sort `s`.
Put `P` at the **bottom** of the hierarchy (`P : Type₀`). Never add a second
impredicative sort above it in the same chain (§10.2).

**Predicative hierarchy.** `Typeᵢ : Typeᵢ₊₁`, `(Typeᵢ, Typeⱼ, Type_max(i,j))`.
Computing `s₃` as a **join** in an order generalizes `max` to non-linear
sort sets. That is what `docs/universes.md` proposes.

**Avoid top-sort pain.** Either have no top sort (an infinite hierarchy, as
in CCω) or accept that `λx:A. s_top`-shaped terms are ill-typed (§5.4).
Universe-valued families (`\c : Bool. Type`) need the universe to have a
type.

**Data/proof separation.** Separate `Set` and `Prop`, allow `(Set, Prop)`,
and forbid `(Prop, Set)` for erasability (§6.7).

**Restricting dependency.** Omit `(*, □)` to forbid types depending on
terms (System F-like languages). Omit `(□, *)` to forbid polymorphism. The
cube is literally a menu.

**Logical framework.** Use λP (LF) as a *meta*-language with `Type` and
`Kind`, and put the object logic in constants and rules (§16). This is the
Dedukti approach, and is arguably what tt already is minus `Type : Type`.

**Checking a spec for consistency red flags:**

1. Any `s : s`, or a cycle `s₁ : s₂ : … : s₁`? Inconsistent (λ*).
2. Two impredicative sorts stacked (`s₁ : s₂`, both impredicative)?
   Inconsistent (λU⁻).
3. An impredicative Σ rule with strong projections? Inconsistent.
4. Is the spec functional? If not, expect to lose unique types and a simple
   algorithm.
5. Does it embed into CCω (or another known-SN system) by a morphism? Then
   it is SN and consistent (§12).

Point 5 is a cheap, sufficient consistency check that a kernel or a
specification author can apply: **find a morphism into CCω**.

---

## 18. tt as a PTS

### 18.1 What tt is today

Ignoring extensions, tt's core is **λ***:

```
S = {Type},  A = {Type : Type},  R = {(Type, Type, Type)}
```

On top of that, tt adds:

| tt feature | PTS-theoretic status |
|---|---|
| `axiom x : A;` | a global context entry `Γ, x:A` (the *start* rule, made global) |
| `let x : A := v;`, `let … in …` | PTS with definitions (Severi–Poll, §14.5) |
| `rule …` | rewriting modulo: λΠ-modulo-style (§16); untrusted |
| `exists`, pairs | Σ-types with rule `(Type, Type, Type)` (§15) |
| `a = b` | a built-in identity-like former landing in `Type` |
| `\x. b` without annotation | domain-free abstraction (§14.4), checked bidirectionally |
| η on λ in `conv` | safe because values erase domain annotations (§14.1) |
| `prim` / `exec` | outside type theory (effects); typed as axioms |

### 18.2 What a PTS view suggests for the redesign

1. **Keep the spec functional.** Then the kernel needs exactly two partial
   functions, `axiom_of(s)` and `pi_rule(s₁, s₂)`, plus a third,
   `sigma_rule(s₁, s₂)`, for `exists`. Everything else in `check.rs` is
   spec-independent.
2. **Replace "check against `Type`" with "infer, whnf, require a sort".**
   This is the `check_type(c, t) -> R<Sort>` refactor in
   `docs/universes.md` §8, and it is literally `whnf(infer(Γ, A)) ∈ S` from
   §13.2.
3. **Infer sorts with `axiom_of`.** `infer(Type)` becomes `axiom_of(Type)`.
   A top sort makes `infer` fail, and §5.4 shows which `example.tt` terms
   that rejects.
4. **Abstraction.** tt never synthesizes λ types (lambdas are only
   checked), so the delicate `(*)` of §13.2 does not arise. The expected Π
   was already checked to be well-formed where it came from.
5. **`sigma_rule` is a separate function** and must never be impredicative.
6. **Consistency red flags (§17) can be checked at declaration time** if
   universes are user-declared.
7. **The Cousineau–Dowek embedding (§16)** can be used today to prototype
   candidate specs without touching the kernel.

### 18.3 A candidate target spec

The CCω-shaped spec from `docs/universes.md`, written as a PTS (finite
version):

```
S = {Prop, Type, Type2}           (Type2 a top sort, or add Type3, …)
A = {Prop : Type, Type : Type2}
Rπ = {(s, Prop, Prop) | s ∈ S}                           -- impredicative Prop
   ∪ {(s₁, s₂, join(s₁, s₂)) | s₂ ≠ Prop}                 -- predicative otherwise
Rσ = {(s₁, s₂, join(s₁, s₂))}                            -- never impredicative
```

with `Prop ≤ Type ≤ Type2` for `join`. It is functional and full. Its Π
part maps into CCω via `Prop ↦ Prop`, `Type ↦ Type₀`, `Type2 ↦ Type₁`,
which preserves `A` and `Rπ`. So that fragment is consistent and normalizing.
The Σ part needs the corresponding argument for ECC-style predicative Σ.
The one non-ECC case, `Σ` of two `Prop`s landing in `Prop`, is just
conjunction and is harmless. All of this holds *modulo user axioms and
rules*. The Hurkens section of
`example.tt` fails at `let U : Type`, because `U` lands in `Type2`.

---

## 19. Open problems

- **Barendregt–Geuvers–Klop conjecture**: weak normalization implies strong
  normalization for every PTS.
- **Expansion postponement** for arbitrary (non-normalizing) PTSs.
- **Fixed-point combinators in λ***: looping combinators are known, but
  whether a genuine fixed-point combinator exists has long been open.
- **Characterizing consistency** syntactically from a specification. There
  is no known decision procedure. Morphisms into known-consistent systems
  are a sufficient criterion only.

---

## 20. Glossary

- **Sort**: a constant of `S`; a "universe".
- **Axiom**: `(s₁, s₂) ∈ A`, written `s₁ : s₂`.
- **Rule**: `(s₁, s₂, s₃) ∈ R`; which products are allowed and their sort.
- **Top sort**: a sort with no type.
- **Pseudo-term**: any syntactically well-formed term, typed or not.
- **Legal**: occurring in some derivable judgement.
- **Functional / injective / full / semi-full**: see §7.
- **Impredicative sort**: `s` with `(s', s, s)` for some `s'` above `s`.
- **Predicative**: products land at least as high as their components.
- **SN / WN**: strongly / weakly normalizing.
- **Consistent**: `Πα:*. α` (or the analogous `⊥`) is uninhabited.
- **Morphism**: a sort map preserving `A` and `R` (§12).
- **CTS**: cumulative type system (§14.6).
- **λΠ-modulo**: LF + rewrite rules; the target of Cousineau–Dowek (§16).

---

## 21. References

Foundational:

- A. Church, *A Formulation of the Simple Theory of Types*, JSL 1940.
- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures
  de l'arithmétique d'ordre supérieur*, thèse d'État, Paris 7, 1972.
- J. C. Reynolds, *Towards a Theory of Type Structure*, 1974.
- P. Martin-Löf, *A Theory of Types*, preprint, 1971 (the inconsistent
  `Type : Type` system).
- Th. Coquand, G. Huet, *The Calculus of Constructions*, Inf. & Comp. 1988.
- R. Harper, F. Honsell, G. Plotkin, *A Framework for Defining Logics*,
  JACM 1993 (LICS 1987).

Pure type systems:

- S. Berardi, *Type Dependence and Constructive Mathematics*, PhD thesis,
  Torino, 1990 (and 1988 technical reports).
- J. Terlouw, *Een nadere bewijstheoretische analyse van GSTT's*, 1989.
- H. Barendregt, *Introduction to Generalized Type Systems*, JFP 1(2), 1991.
- H. Barendregt, *Lambda Calculi with Types*, Handbook of Logic in Computer
  Science vol. 2, 1992. **The standard reference.**
- H. Geuvers, *Logics and Type Systems*, PhD thesis, Nijmegen, 1993.
- H. Geuvers, M.-J. Nederhof, *Modular Proof of Strong Normalization for
  the Calculus of Constructions*, JFP 1991.
- L. S. van Benthem Jutting, *Typing in Pure Type Systems*, Inf. & Comp. 1993.
- L. S. van Benthem Jutting, J. McKinna, R. Pollack, *Checking Algorithms
  for Pure Type Systems*, TYPES 1993.
- R. Pollack, *Typechecking in Pure Type Systems*, 1992.
- E. Poll, *Expansion Postponement for Normalising Pure Type Systems*,
  JFP 1998.
- P. Severi, E. Poll, *Pure Type Systems with Definitions*, LFCS 1994.
- G. Barthe, *Type-Checking Injective Pure Type Systems*, JFP 1999.
- G. Barthe, M. H. Sørensen, *Domain-Free Pure Type Systems*, JFP 2000.
- R. Adams, *Pure Type Systems with Judgemental Equality*, JFP 2006.
- V. Siles, H. Herbelin, *Pure Type System Conversion is Always Typable*,
  JFP 2012.

Paradoxes:

- Th. Coquand, *An Analysis of Girard's Paradox*, LICS 1986.
- D. Howe, *The Computational Behaviour of Girard's Paradox*, LICS 1987.
- A. Meyer, M. Reinhold, *"Type" is not a Type*, POPL 1986.
- L. Cardelli, *A Polymorphic λ-calculus with Type:Type*, DEC SRC 1986.
- Th. Coquand, *A New Paradox in Type Theory*, 1994.
- A. J. C. Hurkens, *A Simplification of Girard's Paradox*, TLCA 1995.

Extensions and embeddings:

- Z. Luo, *ECC, an Extended Calculus of Constructions*, LICS 1989;
  *Computation and Reasoning*, OUP 1994.
- B. Barras, *Auto-validation d'un système de preuves avec familles
  inductives*, PhD thesis, Paris 7, 1999.
- D. Cousineau, G. Dowek, *Embedding Pure Type Systems in the
  Lambda-Pi-Calculus Modulo*, TLCA 2007.
- A. Assaf, *A Calculus of Constructions with Explicit Subtyping*,
  TYPES 2014; *Conservativity of Embeddings in the λΠ Calculus Modulo
  Rewriting*, TLCA 2015.
- D. Hutchins, *Pure Subtype Systems*, POPL 2010.
- G. Gilbert, J. Cockx, M. Sozeau, N. Tabareau, *Definitional
  Proof-Irrelevance without K*, POPL 2019.
- H. Schwichtenberg, *Definierbare Funktionen im λ-Kalkül mit Typen*,
  Archiv für math. Logik 1976.
