# Tarski-style universes in tt

Design notes for an alternative to `docs/universes.md`. Instead of making
the kernel understand a family of Russell-style sorts (`Prop`, `Type`,
`Type2`, `Univalent`, …), the kernel keeps a small, fixed **framework**
with two sorts, `Type : Kind`. Every universe the user cares about is
**declared in the library** as a type of *codes* plus a *decoding* function,
using ordinary `axiom`s and `rule`s.

Background for the PTS vocabulary is in `docs/pts.md`; §16 there introduces
the Cousineau–Dowek encoding this plan builds on.

**Status.** Decided: the **CoC** framework (§4), with **no** automatic
`El` insertion (§7 is deferred). The framework change of §8 is implemented
in `src/check.rs`. `example.tt` builds `Fin` from codes (§2.3). The rest of
this document is still design: the code library of §5, and the elaborator
of §7.

Code blocks marked **(runs today)** check with the CoC kernel, which no
longer has `Type : Type`.

---

## Contents

1. The plan in one page
2. Russell vs. Tarski
3. The framework: `Type : Kind`
4. LF or CoC?
5. Building universes from codes
6. Codes are intensional
7. Implicit decoding, and the `over` idea
8. Kernel changes
9. Migrating `example.tt` and `girard.tt`
10. Open decisions
11. References

---

## 1. The plan in one page

1. **Kernel.** Replace `Type : Type` with `Type : Kind`, where `Kind` is a
   top sort (it has no type). The `forall` formation rules come from a fixed
   table, either LF's or CoC's (§4). There is no sort table, no
   cumulativity, and no universe polymorphism in the kernel. Conversion is
   unchanged.
2. **Library.** Each universe is a type of codes `U : Type` with a decoder
   `El : U -> Type`, one code former per type former it is closed under, and
   one `El` rule per code former. Hierarchies are families indexed by levels
   (`V : Nat -> Type`). Cumulativity is a `lift` code former. Universe
   polymorphism is ordinary quantification over levels.
3. **Elaborator (later).** Writing `El` everywhere is tedious. A layer in
   front of the kernel can insert `El`, levels and lifts automatically,
   possibly scoped by an `over` declaration (§7). The kernel only ever sees
   explicit terms.

What this buys:

- **The kernel stays tiny and theory-neutral.** It never learns what `Prop`
  or `Univalent` means. Those are library choices, like `Nat` and `J` are
  today.
- **Large elimination works without universe polymorphism.** `Fin` computes
  a *code* by ordinary recursion and decodes it (§5.3).
- **Per-universe principles are per-universe axioms.** Univalence holds for
  one code type, and impredicativity for another.

What it costs:

- `El` is noise until an elaborator hides it (§7).
- Codes are intensional (§6).
- The soundness burden moves to the library, as it already has for `Nat`,
  `J` and `W`. The kernel cannot tell a sensible code former from a
  paradoxical one. §4.5 and §5.6 list rules to follow.
- Definitional proof irrelevance still needs kernel support (§5.4).

---

## 2. Russell vs. Tarski

### 2.1 Definitions

**Russell-style.** The elements of a universe *are* types. If `A : Type0`
then `A` can be used directly as a type (`x : A`). There is a single
syntactic category, and `Type0 : Type1` is a typing judgement like any
other. This is what tt, Coq, Lean and Agda present to the user.

**Tarski-style.** A universe is a type `U` of *codes* together with a
decoding function `El : U -> Type`. A code `a : U` is not a type; `El a` is.
This is Martin-Löf's original 1984 formulation. It is also how most model
constructions and the Cousineau–Dowek embedding work.

```
axiom U  : Type;                 // the universe: a type of codes
axiom El : U -> Type;            // decoding
axiom nat : U;                   // a code ...
rule  El nat := Nat;             // ... and what it means
axiom pi : forall a : U. (El a -> U) -> U;
rule  El (pi ?a ?b) := forall x : El a. El (b x);
```

A universe *closed under* a type former has a code former for it, plus a
rewrite rule saying how it decodes. "Universe `U` contains `Nat` and is
closed under Π" is exactly the declaration above.

### 2.2 Why this fits tt

tt's existing philosophy is that the kernel knows Π, Σ, λ and conversion,
and everything else (`Nat`, `Eq`, `W`, `IO`) is an axiom with rewrite rules.
A Tarski universe is just another such signature. The kernel needs no new
concepts to *host* one. It only needs to stop being inconsistent on its own
(§3).

### 2.3 Large elimination without `Type : Type` (runs today)

`example.tt` defines `Maybe` and `Fin` by computing *types*:

```
let Maybe : Type -> Type := \A : Type. exists b : Bool. if (\c : Bool. Type) Unit A b;
let Fin   : forall n : Nat. Type := \n. rec Type Void Maybe n;
```

Both need `Type : Type`. The motive `\c : Bool. Type` returns `Type`, and
`rec Type` passes `Type` as a small type. With a code universe, we compute a
*code* instead, by an ordinary small elimination into `U`, and decode at the
end:

```
axiom U     : Type;
axiom El    : U -> Type;
axiom void  : U;              rule El void  := Void;
axiom unit' : U;              rule El unit' := Unit;
axiom bool  : U;              rule El bool  := Bool;
axiom sigma : forall a : U. (El a -> U) -> U;
rule  El (sigma ?a ?b) := exists x : El a. El (b x);

let maybe : U -> U      := \a. sigma bool (\b. if (\c. U) unit' a b);
let Fin   : Nat -> Type := \n. El (rec U void maybe n);

let fz : Fin (succ zero) := [true, unit];
```

`rec U` only needs `U : Type`, and the motive `\c. U` has type
`Bool -> Type`. Neither needs a type for `Type`. This is the main practical
payoff.

---

## 3. The framework: `Type : Kind`

### 3.1 Sorts

```
S = { Type, Kind }
A = { Type : Kind }          -- Kind is a top sort
```

- `Type` holds *framework types*: `Nat`, `Bool`, `U`, `El a`, `Nat -> Nat`.
- `Kind` holds *framework kinds*: `Type`, `Nat -> Type`, `U -> Type`.

### 3.2 Formation rules

All four candidate rules for `forall x : A. B`, with `A : s₁` and `B : s₂`:

| Rule | Allows | Example |
|---|---|---|
| `(Type, Type) → Type` | functions, dependent functions on data | `Nat -> Nat`, `forall n : Nat. Fin n` |
| `(Type, Kind) → Kind` | type *families* indexed by data | `Nat -> Type`, `U -> Type` |
| `(Kind, Type) → Type` | terms polymorphic over types (impredicative) | `forall A : Type. A -> A` |
| `(Kind, Kind) → Kind` | type *operators* | `Type -> Type`, `forall A : Type. (A -> Type) -> Type` |

- **LF** (λP, the Edinburgh Logical Framework) has the first two.
- **CoC** (λC, the Calculus of Constructions) has all four.

§4 is about choosing between them.

The following are fixed in both:

- **`exists`** is only `(Type, Type) → Type`. A Σ over a kind
  (`exists A : Type. A`) is an impredicative strong Σ, which is inconsistent
  (`docs/universes.md` §6.2). A Σ into a kind (`exists n : Nat. Type`) has
  no sort to live in.
- **`a = b`** requires `a : A` with `A : Type`, and lands in `Type`. Types
  themselves are not compared with `=`.
- **No `Kind`-valued functions.** `\c : Bool. Type` would need type
  `Bool -> Kind`, which is ill-formed because `Kind` has no type
  (`docs/pts.md` §5.4). This is what rules out large elimination into the
  framework, and it is why large elimination goes through codes.

### 3.3 Do users ever write `Kind`?

Rarely. Any type *of* a kind is written with `Type` and arrows
(`axiom El : U -> Type;`), and its sort is inferred. `Kind` is only needed
to annotate a kind-level definition:

```
let Endo : Kind := Type -> Type;     // CoC only
```

`tt.grammar` has no `Kind` token. If this is wanted, there are two options:

- add a token, or
- make `Kind` a reserved identifier that the kernel resolves when it looks
  up a `Var`. The lexer already produces an `Ident` for it, so no grammar
  change is needed.

Without either, kind-level definitions are simply not writable. That is
tolerable at first.

---

## 4. LF or CoC?

### 4.1 Two independent switches

LF and CoC differ by two rules, and each rule means something different:

- **`(Kind, Type)`: polymorphism / impredicativity.** It lets a *term*
  quantify over all types, and the result is again a `Type`. This makes
  framework `Type` impredicative, like System F, Coq's `Prop`, or Coq's
  `-impredicative-set` `Set`.
- **`(Kind, Kind)`: type operators.** These are constants and variables of
  kinds like `Type -> Type`. This is not impredicative: everything stays in
  `Kind`.

The two middle corners of the λ-cube are not useful for tt, because a
library pairs each type former with its intro and elim rules:

- **λPω** (only `(Kind, Kind)`) allows `Eq : forall A : Type. A -> A -> Type`
  but not `refl : forall A : Type. forall a : A. Eq A a a`, which is
  `(Kind, Type)`. You get the type former without its constructor.
- **λP2** (only `(Kind, Type)`) allows `refl`'s shape but not `Eq`'s.

So in practice the choice is LF (neither) or CoC (both).

### 4.2 What each one lets you write

Lines taken from `example.tt`:

| Declaration | LF | CoC |
|---|---|---|
| `axiom Nat : Type;` `axiom succ : Nat -> Nat;` | ✓ | ✓ |
| `axiom El : U -> Type;` | ✓ | ✓ |
| `axiom rec : forall A : Type. A -> (A -> A) -> Nat -> A;` | ✗ `(Kind, Type)` | ✓ |
| `axiom Eq : forall A : Type. forall a : A. forall b : A. Type;` | ✗ `(Kind, Kind)` | ✓ |
| `axiom if : forall P : (Bool -> Type). P true -> …` | ✗ `(Kind, Type)` | ✓ |
| `axiom W : forall A : Type. forall B : A -> Type. Type;` | ✗ `(Kind, Kind)` | ✓ |
| `axiom IO : Type -> Type;` | ✗ `(Kind, Kind)` | ✓ |
| `let Maybe : Type -> Type := …` | ✗ | ✓ type, ✗ body (`\c. Type`) |
| `let Fin := \n. rec Type …` | ✗ | ✗ (`Type` is not a `Type`) |

In LF, **every parametric type former becomes a code former**, and every
eliminator quantifies over codes instead of types.

### 4.3 The same library in each

**CoC.** Unchanged from today:

```
axiom rec  : forall A : Type. A -> (A -> A) -> Nat -> A;
axiom Eq   : forall A : Type. forall a : A. forall b : A. Type;
axiom refl : forall A : Type. forall a : A. Eq A a a;
axiom if   : forall P : (Bool -> Type). P true -> P false -> forall b : Bool. P b;
```

**LF.** Everything is over a level-indexed code universe `V` (§5.2):

```
axiom rec  : forall l : Nat. forall a : V l.
             ElV l a -> (ElV l a -> ElV l a) -> Nat -> ElV l a;
axiom eq   : forall l : Nat. forall a : V l. ElV l a -> ElV l a -> V l;
axiom refl : forall l : Nat. forall a : V l. forall x : ElV l a. ElV l (eq l a x x);
axiom if   : forall l : Nat. forall P : (Bool -> V l).
             ElV l (P true) -> ElV l (P false) -> forall b : Bool. ElV l (P b);
```

All four types are LF-legal:

- `forall l : Nat` is `(Type, _)`.
- `forall a : V l` is `(Type, _)`, because `V l : Type`.
- `P : Bool -> V l` is a `Type`, not a kind.

Note that `eq` *returns a code*. In LF, Eq must live in a universe so that
it can be quantified over.

### 4.4 Polymorphism comes out differently

- **CoC.** `rec : forall A : Type. …` already works for *every* universe at
  once. Every code type `V l` and every decoding `ElV l a` is a framework
  `Type`, so `rec (V l)` and `rec (ElV l a)` are both fine. Eliminators need
  no level arguments. Universe polymorphism is only needed where you
  *build codes*, and there it is ordinary quantification over `l`.
- **LF.** Everything that mentions a type takes a level `l` and a code
  `a : V l`. This is fully universe-polymorphic, Agda style, with levels as
  first-class data and no kernel level solver. The cost is that `l` and
  `ElV l` appear everywhere (§7 is the fix). One perk: statements that
  quantify over all levels (`forall l : Nat. …`) land in framework `Type`,
  so framework `Type` plays the role of Agda's `Setω` for free.

### 4.5 Safety: what impredicativity costs

This is the decisive difference. CoC's `(Kind, Type)` rule means the
framework itself carries logical strength, namely impredicativity, and that
constrains which axioms the library may add. LF has no such strength. It
cannot even *state* the dangerous axioms below.

**Trap 1: code formers over framework types recreate λU⁻.** In CoC, it is
tempting to give a universe of propositions an impredicative quantifier over
*all* framework types:

```
axiom Prop : Type;
axiom Prf  : Prop -> Type;
axiom all  : forall A : Type. (A -> Prop) -> Prop;            // CoC only
rule  Prf (all ?A ?P) := forall x : A. Prf (P x);
```

This is inconsistent. Map λU⁻'s sorts `* : □ : △` to `Prop` (through `Prf`),
framework `Type`, and `Kind`. Then each λU⁻ rule has a counterpart:

| λU⁻ rule | Counterpart in this setup |
|---|---|
| `(*, *)` | `all (Prf p) (\_. q)` |
| `(□, *)` | `all A P` |
| `(□, □)` | `(Type, Type)` |
| `(△, □)` | CoC's `(Kind, Type)` |

λU⁻ is inconsistent by Hurkens' paradox (`docs/pts.md` §10.2). Concretely:

- `Pow X := X -> Prop` is now a `Type`, not a kind.
- `U := forall X : Type. (Pow (Pow X) -> X) -> Pow (Pow X)` lands in `Type`.
- The rest of `girard.tt` goes through.

The same applies to *any* code universe with a former that quantifies over
`A : Type` (Π, Σ, or a "quote" `code : Type -> V l`). In LF, `forall A : Type`
is unwritable, so this whole class of mistakes is excluded by construction.

**Trap 2: classical axioms.** Berardi's paradox (Barbanera & Berardi 1996;
`Coq.Logic.Berardi`) shows that excluded middle in an *impredicative* sort
implies that all elements of a type in that sort are equal. In CoC,
framework `Type` is that sort, and `Bool : Type`. So
`axiom lem : forall A : Type. Sum A (Not A);` gives `true = false` (as
Leibniz equality). Codes then turn that into `False`, through the large
elimination `\b. El (if (\_. U) unit' void b)`. The same argument is why
Coq's impredicative `Set` is incompatible with informative excluded middle.

In LF, excluded middle can only be stated per universe
(`forall l. forall a : V l. ElV l (sum a (not a))`). That is the ordinary,
consistent (with UIP) classical MLTT axiom.

**Trap 3 (both): code formers whose domain is not a code.** This includes:

- a "quote" `code : Type -> U` with `El (code A) := A`, which makes `U` a
  retract of `Type`;
- a code for `U` inside `U` itself.

Either one restores `U : U`. LF prevents the first. Neither framework
prevents the second, because it is a user axiom like any other.

**What each framework rejects in `girard.tt`:**

- Both reject `check Type : Type;` on line 4.
- **CoC** next fails at `let Pow : Type -> Type := \S. S -> Type;`. The body
  is a `Kind`, but the annotation promises a `Type`. Because `Pow X` is a
  kind, the paradoxical `U` lands in `Kind`, and `let U : Type` cannot hold
  either.
- **LF** fails earlier, at `axiom rec : forall A : Type. …`.

### 4.6 Metatheory

- **LF + rewriting** is λΠ-modulo, the theory of Dedukti. Known results:
  - Cousineau–Dowek: every functional PTS embeds soundly.
  - Assaf: conditions under which the embedding is conservative.
  - Dedukti tooling (Blanqui et al.) checks confluence, termination and
    subject reduction of rewrite systems.

  All of these transfer directly.
- **CoC + rewriting** is closer to Coq with user rewrite rules (Cockx,
  Tabareau, Winterhalter, "The taming of the rew", 2021). It is less studied
  as a *logical framework*, and the framework's own impredicativity
  interacts with every encoding.
- In both, the framework alone is strongly normalizing and consistent. That
  only lasts as long as the user's rules are well behaved, which tt does not
  check.

### 4.7 Summary

| | LF | CoC |
|---|---|---|
| Kernel cost | 2 rules | 4 rules |
| `example.tt` port | rewrite every parametric declaration over codes | only `Maybe`/`Fin` change |
| Eliminators | take a level and a code-valued motive | `forall A : Type` covers all universes |
| Framework logic | none (all strength is in the signature) | impredicative `Type` |
| Classical axioms | per universe, safe | over framework `Type`: inconsistent (Berardi) |
| Impredicative `Prop` | `all` over codes; safe (CCω encoding) | `all` over `Type` is λU⁻; must restrict to codes |
| Dangerous code formers | unwritable | writable; discipline required |
| Verbosity without §7 | high | low |
| Known theory | Dedukti / λΠ-modulo | less standard |

**Decision.** tt uses **CoC**. The rules in §5.6 are therefore mandatory:
in particular, never quantify over `A : Type` in a code former or in an
impredicative `all`, and never postulate classical axioms over framework
`Type`.

*Original recommendation, kept for the record:* **LF as the target.** It matches tt's "everything is a
user axiom" philosophy: the framework contributes no logic of its own, so
every principle (impredicativity, classical logic, univalence) is an
explicit, local declaration. Its verbosity is exactly what an elaborator
(§7) can remove.

**CoC as a transition.** Make the framework a kernel switch. Only the
`pi_rule` table differs (§8), so this is cheap. Then `example.tt` keeps
working with two edits while the library is ported to codes. Under CoC,
follow the rules in §5.6.

---

## 5. Building universes from codes

### 5.1 A single universe

§2.3 is a complete small example. To close a universe `U` under a former,
add one code former and one `El` rule:

| Former | Code former | `El` rule |
|---|---|---|
| Π | `pi : forall a : U. (El a -> U) -> U` | `El (pi ?a ?b) := forall x : El a. El (b x)` |
| Σ | `sigma : forall a : U. (El a -> U) -> U` | `El (sigma ?a ?b) := exists x : El a. El (b x)` |
| `Nat` | `nat : U` | `El nat := Nat` |
| `W` | `w : forall a : U. (El a -> U) -> U` | `El (w ?a ?b) := W (El a) (\x. El (b x))` (CoC) |
| identity | `eq : forall a : U. El a -> El a -> U` | `El (eq ?a ?x ?y) := Eq (El a) x y` (CoC), or leave `eq` primitive (LF) |

In LF there is no framework-level `W` or `Eq` to decode into. The code
former *is* the type former, and its intro and elim rules are stated about
`El (w a b)`.

### 5.2 A hierarchy (runs today)

Index codes by levels. `Nat` is used here for brevity. A dedicated level
type `Lvl` with `lz`/`ls` would avoid confusing levels with data, and would
leave room for level-only rules such as `max`.

```
axiom V   : Nat -> Type;
axiom ElV : forall l : Nat. V l -> Type;

axiom uv  : forall l : Nat. V (succ l);                 // V l has a code in V (l+1)
rule  ElV ?k (uv ?l) := V l;

axiom piV : forall l : Nat. forall a : V l. (ElV l a -> V l) -> V l;
rule  ElV ?k (piV ?l ?a ?b) := forall x : ElV l a. ElV l (b x);

axiom liftV : forall l : Nat. V l -> V (succ l);        // cumulativity, explicitly
rule  ElV ?k (liftV ?l ?a) := ElV l a;
```

Two details matter:

- **`El` rules ignore the level argument (`?k`).** If `piV` were indexed by
  `max l m` and the rule matched `ElV (max ?l ?m) (piV …)`, it would stop
  firing as soon as `max` computes to a numeral. The code already carries
  the levels it needs.
- **The `liftV` rule makes cumulativity definitional on decodings.**
  `ElV (succ l) (liftV l a) ≡ ElV l a`, so a lifted code decodes to the
  *same* framework type. This is better than Agda's `Lift` record, where
  `Lift A` and `A` are different types. The codes themselves still differ
  (§6).

There is no single-step choice between universe variables, displacement
and first-class levels (`docs/universes.md` §5). All three reduce to "pass
a different `l`". In particular, displacement's `c^k` is `c (k + l)`.

### 5.3 Large elimination

The rule is: **eliminate into a code universe, then decode.**

- A family `F : A -> Type` defined by recursion is `\x. El (f x)`, where
  `f : A -> U` is defined by ordinary recursion.
- To compute codes *of* `V l`, eliminate into `V (succ l)`, since
  `uv l : V (succ l)` decodes to `V l`.

### 5.4 Prop

- **Impredicative Prop.** Declare `Prop : Type`, `Prf : Prop -> Type`, and
  `all` quantifying over **codes**:

  ```
  axiom all : forall l : Nat. forall a : V l. (ElV l a -> Prop) -> Prop;
  rule  Prf (all ?l ?a ?P) := forall x : ElV l a. Prf (P x);
  axiom propc : V zero;            rule ElV ?k propc := Prop;
  ```

  Because `propc : V zero`, `all` can quantify over `Prop` itself. That is
  impredicativity, and it is the Dedukti encoding of CCω, which is
  consistent. Do **not** quantify over `A : Type` in CoC (§4.5, trap 1).
  Restricting `all` to codes inside a CoC framework is believed safe (it
  blocks the λU⁻ embedding, because the paradoxical `U` has no code). I
  don't know of a published result for that exact combination.
- **Prop ≤ Type0.** Add `prf : Prop -> V zero` with
  `rule ElV ?k (prf ?p) := Prf p`.
- **Large elimination from Prop** is controlled the same way as now. Only
  declare eliminators whose motive is a code universe for propositions where
  that's safe (empty, singleton).
- **Definitional proof irrelevance cannot be encoded.** It needs
  `conv(p, q)` to answer *true* whenever `p, q : Prf P`. That is
  type-directed conversion, which no rewrite rule can express (rules rewrite
  terms, but this is about comparing two arbitrary terms). If you want an
  `SProp`, it is the one universe feature that still requires kernel work
  (`docs/universes.md` §6.3). The kernel could recognise "elements of
  `Prf p`" via a registry entry (§7.3).

### 5.5 Univalent

Declare a separate code family, e.g. `Vu : Nat -> Type` with `ElVu`, its
own `path` code former, and the univalence axiom stated for
`path (uvu l) a b`. Code types are what make this safe:

- **Strict conversion is unaffected.** `ElVu l a` and `ElVu l b` are
  distinct framework types unless they are convertible. Univalence equates
  *codes* propositionally, through `path`.
- **This is 2LTT for free.** Framework conversion and any strict `Eq` play
  the role of the outer level. `Vu` with `path` is the inner, fibrant level.
  A strict `Eq (Vu l) a b` between codes is intensional equality of codes
  (§6), and it can coexist with `path`.
- **Never add `path → Eq`.** That would turn the strict, possibly UIP
  equality into the univalent one. Strict-implies-weak (`Eq → path`) is
  fine.
- **No typecase on `Vu`.** A rule or eliminator that distinguishes codes up
  to equivalence breaks univalence. If it can tell `bool` from
  `sum unit unit`, transporting along `ua` of `Bool ≃ Unit + Unit` proves
  `true = false`.
- **Closure checks are manual.** `Vu` is only closed under Π (resp. Σ, W)
  if you declare `piVu` (resp. …). Funext for `path` is another axiom, or a
  consequence of univalence.

### 5.6 Discipline for code declarations

The kernel can't check these. They are the library's analogue of
positivity and universe constraints.

1. **Code formers take codes.** Domains are `a : V l` and `El a -> V l`,
   never `A : Type`. This is automatic in LF. In CoC it prevents λU⁻ and
   `U : U` (§4.5).
2. **No code for a universe inside itself.** `uv l : V (succ l)`, never
   `V l`.
3. **One code per former.** Derived codes, like `arr a b := pi a (\_. b)`,
   should be `let` definitions, not axioms. Definitions unfold, so they do
   not create new codes (§6).
4. **One `El` rule per code former, with the level argument ignored.**
5. **Eliminators on codes** (`elimU`, typecase) make the universe *closed*
   and its intensionality observable. Omit them for open universes, and
   always omit them for univalent ones.
6. **Impredicative quantifiers range over codes, not framework types.**
7. **In CoC, no classical axioms over framework `Type`.** State them per
   universe.

---

## 6. Codes are intensional

### 6.1 What it means

There are three different notions of "the same type":

1. **Same code.** `c1 ≡ c2 : U`. The codes are convertible as terms.
2. **Same decoding.** `El c1 ≡ El c2`. The framework types are convertible,
   but the codes may differ.
3. **Equivalent decodings.** `El c1 ≃ El c2`. These are isomorphic types,
   which is univalence territory.

In a **Russell** universe, (1) and (2) coincide. A type *is* its own code,
so there's only one representation, and `Nat -> Nat : Type1` is literally
the same term as `Nat -> Nat : Type0`. In a **Tarski** universe, `El` is
just a function, and it need not be injective. Different codes can decode
to the same type. "Codes are intensional" means that **equality of codes is
(1), not (2)**.

### 6.2 An example (runs today)

With the hierarchy from §5.2, there are two natural codes for `Nat -> Nat`
at level 1: lift the level-0 function code, or build a level-1 function
code from lifted parts.

```
let c1 : V (succ zero) := liftV zero (piV zero nat (\x. nat));
let c2 : V (succ zero) := piV (succ zero) (liftV zero nat) (\x. liftV zero nat);

check (\f. f) : ElV (succ zero) c1 -> ElV (succ zero) c2;      // ok: same decoding
check refl (V (succ zero)) c1 : Eq (V (succ zero)) c1 c2;      // error: different codes
```

Both decode to `Nat -> Nat`, so the identity function checks. But `c1` and
`c2` are different elements of `V 1`, so `refl` does not prove them equal.

### 6.3 When it matters

Anything that only looks at codes **through `El`** cannot tell `c1` and
`c2` apart. For example, `isSet : V l -> Type := \a. forall x y : ElV l a. …`
unfolds to the same type for both. The difference is visible exactly where
something looks at a code *without* decoding it:

- **Equality of codes:** `Eq (V l) c1 c2` (above).
- **Families neutral in the code.** An *axiom* indexed by codes (for
  example `Show : V l -> Type`, or a structure carried by codes) gives
  `Show c1` and `Show c2` as distinct, unrelated types.
- **Rules or eliminators that match on codes**, such as a generic `size`,
  decidable equality of codes, or typecase. These compute differently on
  `c1` and `c2`.
- **Inference.** Since `El` is not injective, `El ?a ≡ Nat -> Nat` does not
  determine `?a`. Any elaborator that must *find* a code from a type (§7.2)
  has to choose one.
- **Coercion coherence.** If an elaborator inserts lifts automatically,
  different insertion paths (`lift (pi …)` vs. `pi (lift …) (lift …)`)
  produce different codes. The two paths are only coherent if codes are
  normalized (below).

### 6.4 Remedies

1. **Normalize codes with rewrite rules (runs today).** Make lift commute
   with the code formers:

   ```
   rule liftV ?l (piV ?l ?a ?b) := piV (succ l) (liftV l a) (\x. liftV l (b x));
   ```

   With this rule, `refl` *does* prove `Eq (V 1) c1 c2`. The cost is one
   rule per code former, and confluence and termination become your
   responsibility. Assaf's work on encoding cumulativity in Dedukti shows
   that rules like these are what make such an encoding *complete* and
   conservative: codes must have unique normal forms.
2. **Treat codes as abstract.** Use codes only through `El`: no code
   eliminators, no axioms indexed by codes. Intensionality is then visible
   only through `Eq` on `U`, which you rarely need.
3. **Univalence.** In a univalent universe, `El c1 ≡ El c2` gives the
   identity equivalence, so `ua` yields `path c1 c2`. Codes with the same
   decoding are equal *propositionally*, though still not definitionally.
4. **Avoid redundant codes.** Keep one code former per type former (§5.6,
   rule 3). Lifts remain the main source of redundancy, so remedy 1 is
   usually still needed.

---

## 7. Implicit decoding, and the `over` idea

### 7.1 What has to be inferred

There are three distinct conversions, and they need different machinery:

| Direction | Input | Output | Where it arises |
|---|---|---|---|
| **decode** | a code `a : V l` in a type position | `ElV l a` | binder annotations, `->`, ascriptions, declared types |
| **encode** | a framework type where a code is expected | a code for it | `let T : U := Nat -> Nat`, motives returning `U`, arguments of type `U` |
| **lift** | a code `a : V l` where `V m` is expected (`l < m`) | `liftV …` | cumulativity |

Decode is easy and unambiguous: the decoder is determined by the type of
the code. Encode is hard and ambiguous: `El` is not injective (§6.3), so it
needs a canonical choice. Lift is decode-like for decodings
(`El (lift a) ≡ El a`) but encode-like for codes (coherence, §6.3).

### 7.2 The architectural prerequisite: elaborate, then check

Today `check`/`infer` only *validate* the source term. Afterwards the
caller evaluates the *same* source term (`k.eval(&c.env, ann)` after
`k.check(c, ann, …)`). `eval` is untyped: it cannot know that a variable
`A` in `forall x : A. …` is a code. So `El` insertion is impossible without
changing the shape of the checker:

- `check` and `infer` must **return an elaborated term** (core syntax with
  `El`, levels and lifts explicit). All callers then evaluate and store
  that term instead of the source.
- Ideally this is split into an **untrusted elaborator** (`src/elab.rs`:
  surface to core) and the **trusted kernel** (`src/check.rs`: checks core
  only). Then an elaborator bug produces a kernel error rather than
  unsoundness.
- **Rewrite rules are untyped.** Patterns and right-hand sides are stored
  as source terms and never typechecked. The elaborator therefore cannot
  insert `El` into rules. Either rules stay fully explicit, or rule
  right-hand sides become typechecked. Pattern variables can be given types
  from the head symbol's signature, which would also be a first step toward
  checking subject reduction.
- **Error messages and printing** should be in surface terms. A display
  mode can hide `El`, levels and lifts when printing (Russell-looking
  output over a Tarski core).

### 7.3 Mechanism A: a global decoder registry (no scopes)

Declare once which function decodes which code type:

```
decode El  for U;          // a : U    ⟹  El a
decode ElV for V;          // a : V l  ⟹  ElV l a   (indices passed through)
```

The elaborator's `check_type(t)` infers `t`'s type. If that type is a sort,
`t` is a type. If it is `H i₁ … iₙ` and `H` has a registered decoder `d`,
the result is `d i₁ … iₙ t`. The indices of `H` become the leading arguments
of `d`. This is exactly Coq's *uniform inheritance condition* for
coercions, and Lean's `CoeSort`.

Properties:

- **Deterministic.** It fires only in type positions, and it is driven by
  the head of a type, so allow at most one decoder per head.
- **No scope needed.** It is purely local to the expected-sort check.
- **Sufficient for most of the noise.** With it, the LF signatures of §4.3
  become:

  ```
  axiom rec  : forall l : Nat. forall a : V l. a -> (a -> a) -> Nat -> a;
  axiom if   : forall l : Nat. forall P : (Bool -> V l). P true -> P false -> forall b : Bool. P b;
  ```

  Only the level arguments remain.
- **It also tells the kernel which types are universes.** That makes the
  checks in §5.6 enforceable for registered universes ("no code former of
  `V` takes an `A : Type`"). It would also be the hook for an irrelevant
  sort, "elements of `Prf p` are convertible", if that is ever wanted.

Encode can be added to the same registry:

```
encode Nat    in V := natV;      // Nat, where a V-code is expected
encode forall in V := piV;       // a forall, where a V-code is expected
encode exists in V := sigmaV;
lift   V := liftV;
```

In **check mode** the expected type (`V l`) says which universe to encode
into, so bidirectional checking needs no scope for this either. The
registry's choice *is* the canonical code. A failed encode (e.g. `V l`
itself where a `V l` code is expected) is a universe error, so the
"no `U : U`" check falls out of the registry.

### 7.4 Mechanism B: `over` scopes

Given 7.3, what does a scope add? Three things the registry cannot do:

1. **A default universe in infer mode.** With no expected type
   (`let T := Nat -> Nat`, an unannotated `exists`), the elaborator does not
   know which universe to encode into, if any.
2. **Russell-style reading of `Type`.** Library code is written once, as
   today, and interpreted in a chosen universe.
3. **Parameters.** Abstracting a level, so that one declaration is
   universe-polymorphic.

So `over` is really a *polymorphism / module* mechanism more than a
coercion mechanism. The variants, from lightest to heaviest:

**B1. `over U` as a default.** Only affects (1): inside the scope,
infer-mode encodes go to `U`. Everything else works as in 7.3. It is
predictable, but it buys little.

**B2. `over U` as a reading of `Type`.** Inside the scope, the source word
`Type` means `U`. Each type position is elaborated in one of two modes:

- **Type mode** (binder annotations, declared types). Produce a framework
  type, and decode codes with `El`.
- **Code mode** (checking against `Type`, i.e. against `U`). Produce a
  code, using the encode registry for `forall`, `exists`, `=` and known
  types.

```
over U;
axiom Nat  : Type;                         // ⟹ axiom Nat : U;      (Nat is a code)
axiom zero : Nat;                          // ⟹ axiom zero : El Nat;
let id : forall A : Type. A -> A := \A. \x. x;
                                           // ⟹ forall A : U. El A -> El A
let T : Type := Nat -> Nat;                // ⟹ let T : U := pi Nat (\_. Nat);
```

This is the Cousineau–Dowek translation performed by an elaborator:
Russell surface syntax over a Tarski core. Elaborating the same block
`over U0` and then `over U1` gives two instances. That is universe
polymorphism by re-elaboration, with no kernel support.

It needs an **escape hatch** to the framework `Type` inside the scope. For
example, `over Type` could restore the framework reading, or a separate
keyword could name the framework sort.

**B3. Parametric `over`.** Combine B2 with Coq-style section variables:

```
over l : Nat. V l {
  axiom Eq   : forall A : Type. forall a : A. forall b : A. Type;
  axiom refl : forall A : Type. forall a : A. Eq A a a;
  rule  J ?A ?a ?P ?d ?a (refl ?A ?a) := d;
}
```

elaborates to

```
axiom Eq   : forall l : Nat. forall A : V l. ElV l A -> ElV l A -> V l;
axiom refl : forall l : Nat. forall A : V l. forall a : ElV l A. ElV l (Eq l A a a);
rule  J ?l ?A ?a ?P ?d ?a (refl ?l ?A ?a) := d;
```

- **Inside the block**, uses of `Eq`, `refl`, `J` get `l` inserted
  automatically.
- **Rule patterns** get the parameter inserted syntactically. The
  elaborator knows which globals came from the block. No typing is needed,
  because this right-hand side mentions no types.
- **Outside the block**, the level must be passed explicitly (`Eq zero A a b`),
  unless tt grows implicit arguments. Solving `V ?l ≡ V (succ zero)` is easy
  first-order unification, but metavariables would be a new feature.
- **Lifts** are inserted when a `V l` code meets an expected `V m`. That is
  coherent only with the normalizing rules of §6.4.

### 7.5 Design questions for `over`

- **Scope form.** A statement form (`over U;`, until the next `over` or end
  of file) needs only a keyword. A block form (`over U { … }`) needs braces.
  A per-declaration form (`let f over U : …`) is the most explicit and the
  noisiest.
- **Nesting.** Probably disallowed at first. With parameters, nesting would
  mean multiple level parameters (`l` and `m`) and joins between them,
  which brings back the level algebra (`docs/universes.md` §5.2).
- **What `Type` means** inside the scope (B2), and how to name the
  framework sort.
- **Which declarations are affected.** Do `axiom`, `let`, `rule`, `prim`,
  `check` and `eval` all elaborate under `over`? `prim` types are the
  interesting case: `IO` would become a code former, `io : V l -> V l`.
- **Interaction with the registry.** `over U` should require `U` to have a
  registered decoder, and code mode requires encode entries for the formers
  used.

### 7.6 Suggested staging

1. **Elaborator split** (7.2). There is no user-visible change yet.
2. **Decoder registry** (7.3, decode only). This is the biggest ergonomic
   win, with the least ambiguity.
3. **Encode registry and lifts in check mode**, together with the
   normalizing rules (§6.4).
4. **`over`**, starting with B2 without parameters. Add parameters (B3)
   once it is clear how often explicit levels hurt.

Every stage needs syntax, which means grammar changes to be made by hand:
`decode … for …`, `encode … in … := …`, `lift … := …`, `over …`, and
possibly braces and `Kind`.

---

## 8. Kernel changes

For the framework itself (§3, §4). The elaborator is separate (§7.2).

1. **Values and terms.** Add `V::Kind`, and `Term::Kind` in `src/ast.rs`
   for printing and (optionally) for the reserved identifier from §3.3. The
   parser never produces `Term::Kind` unless the grammar gains a token.
2. **`infer(Type) = Kind`**, and `infer(Kind)` is an error. Today
   `infer(Type)` returns `Type`.
3. **`check_type(c, t) -> R<Sort>`**, where `Sort` is `Type` or `Kind`.
   It infers `t`'s type, weak-head evaluates it, and requires a sort. It
   replaces the ~15 calls to `check(c, t, &V::Type)` for annotations,
   axiom, `let` and `prim` types, ascriptions, and pair annotations. Declared
   constants may have kinds as types (`axiom El : U -> Type`).
4. **`pi_rule(s₁, s₂) -> Option<Sort>`** for `forall` and `->`:
   - LF: `(Type, Type) ↦ Type`, `(Type, Kind) ↦ Kind`.
   - CoC adds `(Kind, Type) ↦ Type` and `(Kind, Kind) ↦ Kind`.

   *Implemented:* CoC only (`pi_rule` in `src/check.rs`). An LF mode would
   be a flag (`--framework lf|coc`). `main.rs` currently treats extra
   arguments as terms, so flags would need parsing first.
5. **`exists`** checks both sides with `check_type` and requires
   `(Type, Type)`.
6. **`a = b`** requires the inferred type of `a` to have sort `Type`.
7. **`check` statements** should run `check_type` on their type.
   `Stmt::Check` currently evaluates `ty` without checking that it is a
   type.
8. **Conversion, evaluation, rules, patterns:** no change beyond `V::Kind`
   being convertible with itself. There is no cumulativity, so there is no
   `sub`.

That is the whole kernel change. Compare `docs/universes.md` §8, which
also needs a sort table, joins, `sub`, and displacement.

---

## 9. Migrating `example.tt` and `girard.tt`

**Under CoC:**

- `girard.tt` must fail. It does so at line 4 (`check Type : Type`), and
  then at `let Pow : Type -> Type` (§4.5). Keep it as a regression test that
  expects failure.
- `example.tt` needs two changes:
  - `Maybe` and `Fin` move to codes (§2.3).
  - The commented `//check Type : Type;` stays commented.

  Everything else (`Void`, `Unit`, `Nat`, Σ projections, `Eq`/`J`, `W`,
  `M`, `Bool`, `IO`) uses only the four CoC rules.

**Under LF:**

- Every declaration in the `(Kind, Type)` or `(Kind, Kind)` rows of §4.2
  is restated over codes, as in §4.3: `absurd`, `only`, `rec`, `first`,
  `second`, `Eq`, `refl`, `J`, `W`, `sup`, `ind`, `if`, `M`, `node`,
  `iter`, `IO`, `pure`, `print`, `bind`. Datatypes stay framework types
  (`Nat : Type`) with codes (`nat : V zero`, `ElV ?k nat := Nat`), or become
  codes only.
- This is the point where the decoder registry (§7.3) pays for itself.

**Order:** implement the kernel switch (done), port under CoC (done for
`example.tt`), then build the code library (§5). Revisiting LF is optional,
and only makes sense once a decoder registry exists.

---

## 10. Open decisions

1. **Framework:** ~~LF, CoC, or both behind a flag?~~ **Decided: CoC.** No
   flag for now. LF remains possible later by dropping two entries from
   `pi_rule`.
2. **Levels:** `Nat`, or a dedicated `Lvl` type? Is there a `max`, or only
   successor plus lifts?
3. **Code normalization:** which "lift commutes with former" rules to add
   (§6.4). This also decides whether automatic lift insertion can be
   coherent.
4. **Prop:** impredicative over codes (§5.4)? Do we want `SProp`, which
   would be the only kernel-level universe feature?
5. **Univalent universe:** a separate code family (§5.5), and what to do
   about a strict `Eq` on its codes.
6. **Elaborator:** split it from the kernel now, or only when decoding
   lands?
7. **Implicit decoding:** **Deferred.** `El` is written by hand for now.
   When it is revisited: global registry only, or also `over`, and which
   `over` (B1, B2 or B3)? Follow the conventions of §5.6 (one decoder per
   code type, indices first) so that a registry can be added without
   changing the library.
8. **`Kind`:** a grammar token, a reserved identifier, or not writable?
9. **Typed rules:** typecheck rule right-hand sides? This is needed for
   implicit decoding inside rules, and is a step toward subject reduction.

---

## 11. References

- Martin-Löf, *Intuitionistic Type Theory* (Bibliopolis, 1984): universes
  à la Russell and à la Tarski.
- Palmgren, *On Universes in Type Theory* (in *Twenty-Five Years of
  Constructive Type Theory*, 1998).
- Luo, *Notes on Universes in Type Theory* (2012): Russell vs. Tarski,
  coercive subtyping with `El` as a coercion.
- Harper, Honsell, Plotkin, *A Framework for Defining Logics* (JACM 1993):
  LF.
- Coquand & Huet, *The Calculus of Constructions* (Information and
  Computation, 1988).
- Cousineau & Dowek, *Embedding Pure Type Systems in the
  Lambda-Pi-Calculus Modulo* (TLCA 2007).
- Assaf, *A Framework for Defining Computational Higher-Order Logics*
  (PhD thesis, 2015), and *A Calculus of Constructions with Explicit
  Subtyping* (TYPES 2014): Tarski encodings of cumulative universes, and
  conservativity.
- Dybjer, *A General Formulation of Simultaneous Inductive-Recursive
  Definitions in Type Theory* (JSL 2000): universes as inductive-recursive
  definitions.
- Kovács, *Generalized Universe Hierarchies and First-Class Universe
  Levels* (CSL 2022).
- Hurkens, *A Simplification of Girard's Paradox* (TLCA 1995).
- Barbanera & Berardi, *Proof-Irrelevance out of Excluded-Middle and
  Choice in the Calculus of Constructions* (JFP 1996); `Coq.Logic.Berardi`.
- Saïbi, *Typing Algorithm in Type Theory with Inheritance* (POPL 1997):
  coercions and the uniform inheritance condition.
- Cockx, Tabareau, Winterhalter, *The Taming of the Rew* (POPL 2021):
  rewrite rules in a CoC-like theory.
- Annenkov, Capriotti, Kraus, Sattler, *Two-Level Type Theory and
  Applications* (2019).
- McBride, *Crude but Effective Stratification* (2011/2012).
