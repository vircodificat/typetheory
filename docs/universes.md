# Universes in tt

> **Status:** tt now uses the "fixed built-ins" option of §3.2: a
> cumulative hierarchy `Type = Type0 : Type1 : ...` with subtyping (§4.1),
> without universe polymorphism and without `Prop`. See `docs/cubical.md`
> §3.1. The rest of this document is the original design discussion.

Design notes for removing `Type : Type` from the tt kernel and replacing it
with a principled universe system. This is a design document, not a
description of implemented behavior.

## 1. Where we are

tt has a single universe, `Type`, with the rule `Type : Type`. Every type
former lands in it:

| Form            | Kernel rule today                          |
|-----------------|--------------------------------------------|
| `Type`          | `Type : Type`                              |
| `A -> B`        | `A : Type`, `B : Type` ⟹ `Type`            |
| `forall x:A. B` | `A : Type`, `x:A ⊢ B : Type` ⟹ `Type`      |
| `exists x:A. B` | same as `forall`                           |
| `a = b`         | `a, b : A` ⟹ `Type`                        |

This is simple but **inconsistent**: the "Girard's paradox" section of
`example.tt` builds a closed term `lem2 lem3 : forall A : Type. A` using no
axioms (Hurkens' simplification of Girard's paradox). The section is a
regression test: once universes are in, `let U : Type := ...` must fail,
because `U` quantifies over all of `Type` and so has to land in a bigger
universe.

`example.tt` also *relies* on `Type : Type` in ordinary code:

```
let Maybe : Type -> Type := \A : Type. exists b : Bool. if (\c : Bool. Type) Unit A b;
let Fin   : forall n : Nat. Type := \n. rec Type Void Maybe n;
```

- `if (\c : Bool. Type) ...`: the motive `P : Bool -> Type` returns `Type`.
- `rec Type ...`: `rec : forall A : Type. ...` is given `Type` itself.

Both are **large eliminations** (computing a type by recursion). Any universe
design has to say how these get written. See §5 (polymorphism).

## 2. Vocabulary

**Sort / universe.** A type whose elements are types. Written `s`, `s₁`, ….

**Axiom (in the PTS sense).** A pair `s₁ : s₂` saying which universe a
universe lives in. A universe without one is a *top* sort. It is a valid
type but has no type itself, like `□` in the Calculus of Constructions.

**Rule.** A triple `(s₁, s₂, s₃)`: if `A : s₁` and `x:A ⊢ B : s₂` then
`forall x:A. B : s₃`. A separate rule set may be given for `exists`.

**Predicative.** `forall x:A. B` lands in a universe at least as large as
both `A`'s and `B`'s. You may only quantify over what is already "below" you.

**Impredicative.** A universe `s` is impredicative if `forall x:A. B : s`
whenever `B : s`, *regardless of how large `A` is*. The standard example is
`Prop`, where `forall P : Prop. P` is itself a `Prop`. This gives System F
style encodings:

```
let False : Prop := forall P : Prop. P;
let And   : Prop -> Prop -> Prop := \A. \B. forall P : Prop. (A -> B -> P) -> P;
let Leq   : forall A : Type. A -> A -> Prop := \A. \a. \b. forall P : A -> Prop. P a -> P b;
```

**(Definitionally) proof-irrelevant.** A universe `s` is irrelevant if any
two inhabitants of the same `P : s` are convertible. This is a statement
about *conversion*, not about formation.

**Cumulative.** If `s₁ ≤ s₂` then every `A : s₁` is also `A : s₂`, without
an explicit coercion.

### Impredicative vs. irrelevant

These are independent switches:

|                   | relevant                          | irrelevant               |
|-------------------|-----------------------------------|--------------------------|
| **predicative**   | `Type` in every system            | Agda's `Prop`            |
| **impredicative** | Coq's `Prop`, Coq `-impredicative-set` | Lean's `Prop`, Coq's `SProp` |

They are often paired because each covers a weakness of the other:
impredicativity is only safe if you cannot extract large information from
proofs, and irrelevance *forces* that restriction (see §6).

## 3. Core proposal: universes as a declared PTS

tt already lets users declare `Nat`, `Eq`, `W`, … as axioms with rewrite
rules. Universes fit the same style: the user declares a **Pure Type
System** (PTS) specification and the kernel enforces it.

### 3.1 What a declaration carries

Per universe:

1. its name;
2. an optional type (the PTS axiom), and none for a top sort;
3. its position in a `≤` order (cumulativity);
4. flags: `impredicative`, `irrelevant`;
5. (if displacement is used, §5.3) its successor under shifting.

Instead of an explicit rule table, the kernel derives the formation rules
from the order and flags:

- `forall x:A. B` with `A : s₁`, `B : s₂`:
  - if `s₂` is impredicative, the result is in `s₂`;
  - otherwise it is in `join(s₁, s₂)`, and it is an error if no join exists.
- `exists x:A. B` is in `join(s₁, s₂)`. It is **never** impredicative (§6.2).
- `a = b` with `a : A : s` is in `s`, or in a designated sort (§7).

### 3.2 Illustrative syntax

Syntax is not decided. It needs a change to `tt.grammar`, which is
maintained by hand.

```
universe Type2;                              // top sort
universe Type      : Type2;
universe Prop      : Type   impredicative;   // optionally also `irrelevant`
universe Univalent : Type2;

order Prop <= Type <= Type2;
order Univalent <= Type;                     // 2LTT-style; see §7
```

Alternatives for the same information:

- **Combined form.** `universe Prop : Type <= Type impredicative;`
- **Explicit PTS rules.** `pi Type Prop Prop;`, `sigma Type Type Type;`.
  This is maximally flexible: it can express exotic systems, including
  non-functional PTSs. It is also verbose and easy to get wrong. Joins are a
  convenient default, and explicit rules could be an override.
- **Fixed built-ins.** Hard-code `Prop`, `Type`, `Type1`, … in the kernel
  and drop declarations entirely. Simplest to implement, least flexible.

### 3.3 Declaration-time checks the kernel can make

- The `≤` relation is a partial order: no cycles.
- No universe is (transitively) its own type. That would be `U : U` again.
- **At most one impredicative universe per chain.** System U⁻ (`* : □ : △`,
  with both `*` and `□` impredicative) is inconsistent by Girard's paradox.
  So `Prop` impredicative *and* `Type` impredicative over `Type2` must be
  rejected. Side-by-side impredicative sorts, like Coq's `Prop` and
  `-impredicative-set` `Set`, are a gray area; disallow them by default.
- Joins needed by existing declarations exist (or are checked lazily at use).

These checks can't make the system *sound*: axioms and rewrite rules are
trusted, so `axiom bad : Type2 -> Type` can still break things. They just
catch the obvious mistakes.

## 4. Cumulativity vs. explicit lifts

### 4.1 Cumulativity (recommended)

Add a subtyping check `sub(A, B)` used in `check` where the kernel today
calls `conv`:

- `Sort s₁ ≤ Sort s₂` iff `s₁ ≤ s₂`;
- `Pi`: domains convertible (Coq-style; contravariance is possible but
  rarely worth it), codomains compared with `sub`;
- `Sigma`: both components covariant;
- otherwise fall back to `conv`.

Pros: `Nat : Type` is usable as `Nat : Type2` for free, and the joins of
§3.1 make sense. Cons: subtyping makes inference less principal, and it
interacts with universe polymorphism (two instantiations may both work).

### 4.2 Explicit lifts (alternative)

A non-cumulative hierarchy with `Lift : Type -> Type2`, `lift : A -> Lift A`,
`lower : Lift A -> A`, plus rules. This is what Agda does without
`--cumulativity`. Pros: no subtyping in the kernel, since lifts are ordinary
axioms. Cons: noise everywhere, and `Lift (A -> B)` and `Lift A -> Lift B`
are different types.

### 4.3 Russell vs. Tarski

Everything above is **Russell-style**: elements of a universe *are* types.
The **Tarski-style** alternative has a universe be a type of *codes*, with a
decoding function:

```
axiom U  : Type;
axiom El : U -> Type;
axiom nat  : U;            rule El nat := Nat;
axiom pi   : forall a : U. (El a -> U) -> U;
rule  El (pi ?a ?b) := forall x : El a. El (b x);
```

This already works in tt today with no kernel change, and it is a good way
to add *small, closed* universes (e.g. a universe of finite types, or a
universe closed under exactly the formers you want). It doesn't replace a
real hierarchy, because `U` itself still needs a home. But it is the
simplest way to experiment with "a universe with special properties" before
committing kernel support.

## 5. Universe polymorphism

This is the hardest part and the one that most affects day-to-day use.
Without it, `rec`, `if`, `Eq`, `W`, `first`, `second`, … have to exist once
per universe level.

### 5.1 Duplicate declarations

Declare `rec`, `rec2`, … by hand. Zero kernel cost, and terrible to use.
It is acceptable only as a stopgap.

### 5.2 Universe variables (Lean / Coq style)

```
axiom rec.{u} : forall A : u. A -> (A -> A) -> Nat -> A;
let Fin : Nat -> Type := \n. rec.{Type2} Type Void Maybe n;
```

Globals are prenex-polymorphic over universe variables, and uses
instantiate them (explicitly, or inferred by a constraint solver). Pros:
expressive and well understood. Cons:

- Pi sorts become symbolic (`join(u, v)`, `succ u`), so you need a small
  level algebra and constraint checking.
- Named sorts with special behavior (`Prop`, `Univalent`) don't fit a level
  algebra cleanly. Either variables range only over the "plain" hierarchy,
  or you need sort variables with case analysis on impredicativity (Coq's
  "template polymorphism" and its `Prop` special cases show how messy this
  gets).
- **Typical ambiguity** (Coq): users write `Type` everywhere and the kernel
  infers a consistent assignment of levels from a constraint graph. It's
  pleasant to use, but the error messages are notoriously confusing.

### 5.3 Displacement (recommended for tt)

From McBride's "Crude but Effective Stratification", developed in Favonia
et al., "An Order-Theoretic Analysis of Universe Polymorphism" (mugen):

- every global is declared once, at the lowest level it makes sense;
- `c^k` means "`c` with every universe in its type and body shifted up `k`
  steps";
- each universe declares how it shifts: `Type ↦ Type2 ↦ Type3 ↦ …`, and
  `Prop ↦ Prop` (fixed).

```
let Fin : Nat -> Type := \n. rec^1 Type Void Maybe n;
```

Why it fits tt:

- no level variables, no constraint solver;
- shifting only applies to *global constants*, which the kernel already
  looks up by name;
- a shifted rule is the original rule with shifted sorts, so rewrite rules
  carry over mechanically;
- it works naturally with cumulativity.

Cons: you need an unbounded chain of universes (or a fixed finite one where
shifting off the top is an error), and the `^k` annotations are explicit.

### 5.4 First-class levels (Agda style)

A type `Level` with `lzero`, `lsuc`, `_⊔_`, and `Type : (l : Level) -> Type (lsuc l)`.
Statements quantifying over all levels land in `Setω`. This is maximally
expressive, but it is the largest kernel change, it needs a normalizer for
level expressions, and it again fits poorly with named special sorts.

## 6. Prop

### 6.1 Impredicativity

This is one branch in the `forall` formation rule (§3.1). It unlocks the
System F encodings of §2.

### 6.2 What must be restricted

- **No impredicative `exists`.** If `exists A : Prop. A : Prop` with strong
  projections, you can pack all propositions into one, which gives a type
  of all propositions inside `Prop`. That is effectively `Prop : Prop`
  (Hurkens' paradox again). So `exists` always lands in the join.
- **No large elimination** out of `Prop` in general. You cannot compute a
  `Type` by case analysis on a proof. In tt this is *not a kernel check*:
  eliminators are user-written axioms, so the restriction is "don't declare
  `or_rec : forall P : Or A B -> Type. ...`". The kernel trusts axioms anyway.
- Exceptions that are safe: eliminating from empty and singleton
  propositions (`False`, `True`, `Eq`, conjunctions), as in Coq's
  "singleton elimination". Again, this is a property of declared axioms.

### 6.3 Irrelevance

If `Prop` (or a separate `SProp`) is `irrelevant`:

- **Conversion becomes type-directed.** Before comparing `p` and `q`
  structurally, the kernel must know their type, and if that type lives in
  an irrelevant sort, it answers `true`. Today `conv` compares two values
  without types (`conv(&a, &b)` via `quote`). So either:
  - pass the type into `conv` and do type-directed comparison under binders
    (the standard approach), or
  - annotate neutral terms with their types so the sort can be recovered
    during `quote`.
- **Elimination into relevant types must be restricted** for soundness of
  the *theory*, not just the logic. If `inl x ≡ inr y` and you can case on
  them into `Bool`, the kernel derives `true ≡ false`. Only "no-information"
  eliminators (`absurd`) are allowed.
- If `Eq` lands in an irrelevant sort, **UIP holds definitionally**.

Options: make `Prop` both impredicative and irrelevant (Lean), keep them
apart (Coq's `Prop` + `SProp`), or skip irrelevance initially. It is the
more expensive of the two flags.

## 7. Equality and the Univalent universe

### 7.1 The conflict

Univalence says that, for the identity type `Id` of a universe `U`,
`Id U A B ≃ (A ≃ B)`. Univalence is **inconsistent with UIP for the same
`Id`**: `not : Bool ≃ Bool` would give a path `Bool = Bool` distinct from
`refl`.

So any universe design has to decide what tt's equality means:

- the built-in `a = b` (`Term::Eq`) and
- the user's `Eq`/`refl`/`J` axioms.

UIP sneaks in via:

- an irrelevant sort for `=`;
- a K-style rule. Note that `rule J ?A ?a ?P ?d ?a (refl ?A ?a) := d` is
  plain J. A rule matching `J ... ?a ?p` with an arbitrary proof `?p` would
  be K;
- conversion that identifies all proofs of `a = a`.

### 7.2 Design: two-level type theory (recommended if you want both)

2LTT (Annenkov, Capriotti, Kraus, Sattler) has two layers:

- an **outer** universe (`Type`) with a *strict* equality `=` that may
  satisfy UIP and may be irrelevant;
- an **inner, fibrant** universe (`Univalent`) with its own `Path` type,
  and univalence stated only for `Path`;
- a coercion inner → outer (`Univalent ≤ Type` with cumulativity), but
  **not** the other way around;
- the strict `=` on inner types is fine. It just isn't the equality that
  univalence talks about.

This is consistent and matches the `order Univalent <= Type` sketch in §3.2.
`Univalent` must be closed under `forall`, `exists` and `Path`. That means
an extra check: `forall x:A. B` stays in `Univalent` only if both `A` and
`B` are fibrant. Funext for `Path` is then an axiom (or a consequence of
univalence).

### 7.3 Alternatives

- **One univalent world.** No strict equality at all: `=` *is* the path
  type, there is no UIP anywhere, and no irrelevant `Eq`. This is Book HoTT
  as an axiom. It is simpler, but you lose strict equality for
  meta-reasoning, and `J` on `ua` won't compute (it's a postulate).
- **Cubical.** Make univalence compute (interval, Kan operations). This is
  far beyond a minimal kernel.
- **Setoid / observational TT.** Equality defined by recursion on types,
  which gives funext and propext with UIP. It is incompatible with
  univalence, but a compelling alternative if what you actually want is
  extensionality rather than univalence.

## 8. Kernel changes (for when we implement)

Concrete touch points in `src/check.rs` (and `src/prim.rs`):

1. **Values.** Replace `V::Type` with `V::Sort(Name)`. `Term::Type`
   becomes `Term::Sort(Name)`, or sorts become ordinary identifiers resolved
   against a sort table in `Globals`.
2. **"Is a type" checks.** There are ~15 call sites of
   `check(c, t, &V::Type)` (annotations, axiom and definition types,
   `prim` types). Replace them with `check_type(c, t) -> R<Sort>`, which
   infers `t`'s type and requires it to be a `V::Sort`, returning the sort.
   This is the main refactor, and it is mechanical.
3. **Formation.** `infer` for `Arrow` / `Forall` / `Exists` / `Eq` uses the
   sorts returned by `check_type` to compute the result sort (§3.1) instead
   of returning `Type`.
4. **Sorts' own types.** `infer(Sort s)` returns its declared axiom, or
   errors for a top sort.
5. **Cumulativity.** Add `sub` and use it at the infer→check boundary.
6. **Patterns.** `match_pat` for `Term::Type` becomes sort-name equality.
7. **Displacement.** A `shift(k, term)` on global types/values/rules, applied
   when a `c^k` reference is resolved. Caching per `(c, k)` avoids
   re-shifting.
8. **Irrelevance (optional, later).** Type-directed `conv` (§6.3).

## 9. Open decisions

1. Cumulativity or explicit lifts? *(Recommended: cumulativity.)*
2. Polymorphism: displacement, universe variables, or levels?
   *(Recommended: displacement.)*
3. Is `Prop` irrelevant, impredicative, both, or split into `Prop`/`SProp`?
4. What universe does built-in `a = b` land in, and does it have UIP?
   This decides whether `Univalent` follows the 2LTT design.
5. Declared PTS (joins + flags), explicit rule tables, or fixed built-ins?
6. Should there be an escape hatch (`--type-in-type`, or a `universe Type : Type`
   declaration that is accepted with a warning) for experiments like the
   Girard section?

## References

- Barendregt, *Lambda Calculi with Types* (1992): pure type systems.
- Girard, *Interprétation fonctionnelle et élimination des coupures…* (1972).
- Hurkens, *A Simplification of Girard's Paradox* (TLCA 1995).
- Coquand, *An Analysis of Girard's Paradox* (LICS 1986).
- Harper & Pollack, *Type Checking with Universes* (1991): typical ambiguity.
- McBride, *Crude but Effective Stratification* (2011/2012).
- Favonia, Angiuli, Mullanix, *An Order-Theoretic Analysis of Universe
  Polymorphism* (POPL 2023).
- Gilbert, Cockx, Sozeau, Tabareau, *Definitional Proof-Irrelevance without
  K* (POPL 2019): `SProp`.
- Annenkov, Capriotti, Kraus, Sattler, *Two-Level Type Theory and
  Applications* (2019).
- Altenkirch, McBride, Swierstra, *Observational Equality, Now!* (2007).
