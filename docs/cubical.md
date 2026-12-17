# Cubical tt

tt's kernel is a cubical type theory in the style of CCHM (Cohen, Coquand,
Huber, Mörtberg), with a cumulative universe hierarchy. Univalence is a
theorem, and transport along it computes. `cubical.tt` goes through the
features in order. This document describes the language and the kernel.

## 1. What changed

| Before | Now |
|---|---|
| `Type : Type` (inconsistent; see `girard.tt`) | `Type = Type0 : Type1 : Type2 : ...`, cumulative |
| Types are axioms with untyped rewrite rules | `data` declarations with `elim`. Axioms and rules remain, but rules are now typechecked |
| `a = b`: a built-in type with no rules | `a = b` is the path type |
| `first` / `second` axioms | `p.1`, `p.2` |
| Untyped conversion on syntax | Type-directed conversion with eta for functions, pairs, paths and glue elements |
| Name-based environments (capture-prone) | Globally unique binder ids; no capture, trivial read-back |

The binder syntax `forall a : A : B` is gone (use `.`). `example.tt`,
`girard.tt` and `scratch_maybe.tt` are written for the old kernel and no
longer check.

## 2. Names

The usual cubical names are terse. These are the ones tt uses:

| Cubical Agda / cubicaltt | tt | Notes |
|---|---|---|
| `i0`, `i1` | `0`, `1` | |
| `~ i`, `i ∧ j`, `i ∨ j` | `~i`, `i /\ j`, `i \/ j` | |
| `PathP A a b` | `Path A a b` | `A` may be a line `\i. T`, a path of types, or a type |
| `_≡_` | `a = b` | homogeneous; the type is inferred from `a` |
| `λ i → t`, `<i> t` | `\i. t` | checked against a path type, or `\i : I. t` |
| `transp (λ i → A) i0 a` | `transport A a` | |
| `comp`, `hcomp` | `compose A a [ φ => \i. u ]` | one operation; homogeneous when `A` is a single type |
| `fill`, `hfill` | `fill A a [ φ => \i. u ]` | returns the filler as a path |
| `Partial`, `primPOr`, `IsOne`, `inS` | (none) | systems are written inline: `[ φ => u, ψ => v ]` |
| `Glue`, `glue`, `unglue` | `Glue A [φ => [T, e]]`, `glue [φ => t] a`, `unglue g` | |
| `split` / pattern matching | `elim { c x ih => t \| ... }` | |

## 3. The language

### 3.1 Universes

`Type n : Type (n+1)`. `forall` and `exists` land in the larger of the two
levels involved. `Path A a b` and `Glue A [..]` land in `A`'s level. A data
type lives where it is declared, and its constructor arguments must fit
there. A type at level `m` is accepted wherever a type at level `n >= m`
is expected. Checking uses subtyping (`Kernel::cmp_ty` in `Sub` mode),
covariant in codomains, in components and in path families.

There is no universe polymorphism. Generic combinators can be stated at
`Type1`: they then also apply to `Type`-level arguments, by cumulativity
(see `refl`, `sym`, `trans` in `cubical.tt`). Values do not record levels,
so for example `Equiv` at `Type1` and the kernel's internal `Equiv` are
convertible.

### 3.2 Data types

```
data Nat : Type := zero | succ (n : Nat);
data Maybe (A : Type) : Type := nothing | just (a : A);
let plus : Nat -> Nat -> Nat := elim { zero => \n. n | succ m r => \n. succ (r n) };
```

Parameters are explicit arguments of the type former and of every
constructor (`just Nat zero`). Recursive arguments must be exactly
`D params`. Anything else that mentions `D` is rejected, which ensures
strict positivity.

`elim { ... }` is checked against a function type `forall x : D ps. P x`,
and the motive `P` is read off that type. A case binds the constructor's
arguments, optionally followed by one induction hypothesis per recursive
argument. Recursion is structural, through the hypotheses: there is no
general recursion.

### 3.3 The interval, paths and faces

`I` is not a type. It only appears as the annotation in `\i : I. t`.
Dimension variables are bound by path abstractions (and by the walls of
`compose`/`fill`). For `p : Path A a b`, `p 0` reduces to `a` and `p 1` to
`b` even when `p` is a variable: neutral values carry their types for
this.

A face formula is built from `r = 0`, `r = 1`, `/\`, `\/` (and `0`, `1`).
A system `[ φ1 => u1, φ2 => u2 ]` gives a value on each face. Each branch
is checked in the context restricted to (each conjunction of) its face,
and overlapping branches must agree.

### 3.4 Kan operations

`compose A a [ φ => \i. u ]`:

- `A` is a line of types: `\i. T`, a path between types, or a type;
- `a : A 0`;
- the walls `\i. u` are paths over `A` (lambdas binding the direction, or
  any path term), with `u 0 = a` on `φ`.

The result is the lid of the box, in `A 1`. It equals `u 1` on `φ`.
`fill` with the same arguments is the box's filler: a path over `A` from
`a` to the lid. `transport A a` is `compose A a []`.

### 3.5 Glue

`Glue A [ φ => [T, e] ]` with `e : Equiv T A` is a type that is `T` on
`φ` and "is" `A` elsewhere. `glue [ φ => t ] a` is an element of it,
provided `a` is `e.1 t` on `φ`. `unglue g : A`. Univalence is then a
definition:

```
let ua : forall A B : Type. Equiv A B -> A = B :=
    \A B e i. Glue B [ i = 0 => [A, e], i = 1 => [B, idEquiv B] ];
```

The kernel uses the following structure for equivalences. User
definitions must match it, up to conversion:

```
isContr A     = exists c : A. forall x : A. c = x
fiber f y     = exists x : A. y = f x          -- note: y = f x
isEquiv f     = forall y : B. isContr (fiber f y)
Equiv A B     = exists f : A -> B. isEquiv f
```

These live in a small prelude (`PRELUDE` in `src/check.rs`) under names
starting with `__`.

## 4. The kernel

### 4.1 Files

| File | Contents |
|---|---|
| `interval.rs` | fresh names; De Morgan formulas in normal form; faces; systems |
| `core.rs` | core terms (output of elaboration) and the pretty-printer |
| `value.rs` | values, environments, closures |
| `eval.rs` | globals, evaluation, nominal substitution, eliminators, Kan operations |
| `conv.rs` | conversion, subtyping, read-back |
| `check.rs` | bidirectional elaboration of surface terms; statements; `data` |
| `prim.rs` | primitives and `exec` |

### 4.2 Names and binding

Every binder, both term and dimension binders, gets a globally fresh id
from one counter (`interval::fresh`). A rigid variable created while
checking under a binder uses that binder's id. A dimension variable's id
is also its name in values. Read-back is therefore structural: a value
mentioning rigid variable `x` reads back to `Var(x)`, which is valid in
the scope it came from. This is how `unglue g` can store its Glue type's
data in the core term. Because bound names are always fresh, substitution
never captures.

### 4.3 Nominal values

Evaluation is eager and produces values in weak head normal form.
`Kernel::act(v, i, φ)` substitutes a formula for a dimension name
throughout a value (through closures' environments). Since substitution
can unblock computation (`p i` with `i := 0`, a system becoming total, a
stuck composition becoming computable), `act` re-runs eliminations on
neutral values and Kan operations rather than copying them. Restricting
to a face is a sequence of `act`s.

### 4.4 Composition, type by type

`comp i A [φ ↦ u] a0` (`eval.rs`), after checking whether the system is
total:

- **Path**: a path abstraction whose body composes pointwise, with the
  endpoints added as walls.
- **Sigma**: componentwise. The second component composes over the
  filler of the first.
- **Pi**: a canonical value `CompFun`. Applying it to `y` transports `y`
  back along the domain and composes in the codomain.
- **Data**: if the base and all walls are the same constructor, compose
  the arguments along the constructor's telescope. Otherwise the
  composition is stuck.
- **Universe**: `Glue A0 [φ ↦ (E 1, e)]`, where `e` transports `idEquiv`
  backwards along each wall `E`.
- **Glue**: the CCHM algorithm (§6.2 of the paper). Unglue and compose in
  the base. Where `φ` does not depend on the direction, also compose in
  `T`. Then, on each face of `φ(1)`, extend the partial fiber over the
  base composite to a total one using the contractibility of fibers, and
  correct the base along it.
- **Neutral types**: stuck (`Ne::Comp`).

**Regularity.** Parameterless data types whose constructor arguments are
all regular (Bool, Nat, Unit, ...) satisfy `transport D x ≡ x` even for
variable `x`. This is what makes `uaβ` judgmental for them, e.g.
`transport (ua not) true ≡ false`. Other types (Glue, the universe,
neutral types) do not have it, as in CCHM. For example
`transport (ua e) x ≡ compose B (compose B (e.1 x) []) []` for an abstract
`B`, and `uaBeta` in `cubical.tt` proves the expected equation.

### 4.5 Conversion

Conversion is type-directed. At Pi, Sigma and Path types it compares
after applying, projecting, or applying to a fresh dimension, which gives
eta. At a Glue type it compares the ungluings and, on each face, the
glued parts. At data types it compares constructors argument by argument.
Neutral terms are compared structurally. `Type m <= Type n` subtyping is
used wherever a type is checked against an expected one.

## 5. Trust and limitations

- Axioms and rules are trusted. Rules are typechecked (patterns bind
  holes at the types they are used at, and the right-hand side is checked
  against the left-hand side's type), but confluence and termination are
  not checked.
- No higher inductive types. They would need `compose` as a constructor
  of the data type.
- No universe polymorphism. No first-class `Partial`/`Sub` types: systems
  can't be abstracted over, so for example `unglueIsEquiv` is written
  inline in the univalence proof, for the specific face `i = 0 \/ i = 1`.
- No Swan identity types, so `J` computes on `refl` only up to a path
  (`JRefl`).
- Comparing two stuck eliminations uses untyped fresh variables for the
  case binders, so it may miss some equalities that depend on boundary
  rules.
- Values are acted on eagerly. That is simple, and fast enough for
  `cubical.tt` (about 50ms), but larger developments would want lazy
  substitutions.
