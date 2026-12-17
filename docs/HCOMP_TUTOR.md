# Cubical Type Theory Tutoring: Handoff

This file records a tutoring session so it can be continued by someone else, or
by a fresh agent session. It covers who the student is, how they prefer to be
taught, what has been covered, and what comes next.

## Background

The student designed `tt`, a small Martin-Löf type theory kernel. Its original
way of adding types was axiom-driven:

- `axiom` declares a type, its constructors, and its eliminator;
- `rule` adds a reduction rule, such as a β-rule.

The `cubical` branch added cubical type theory differently: built-in `data`
declarations, plus built-in Kan operations in `src/eval.rs`. The student wants
to explore **an axiom-and-rule design for cubical type theory**. To judge that,
they first need to understand the cubical primitives.

**The goal of the tutoring** is to build enough understanding of `hcomp`,
`transport` and `fill` to reason about which parts of cubical type theory
could be expressed as `axiom` plus `rule`, and which must stay built into the
kernel.

## The student

- An expert in MLTT; a beginner in cubical type theory.
- Reasons precisely, and catches imprecision. For example, they pointed out
  that De Morgan expressions can also be substituted for interval variables.
- Asks for precise rules, not intuition alone. For example: "What is the
  precise rule?"

## How to teach (important)

Earlier attempts failed because they introduced too many new terms at once. The
student explicitly asked for this format:

1. **One concept per message.** Define it fully before using it.
2. **End each message with a short check question**, and wait for the answer
   before moving on.
3. **Never use a term before defining it.** Avoid jargon such as Kan,
   cofibration, partial element, extension type, `Glue`, regularity, or
   `PathP`, unless it has just been introduced properly.
4. **Write explicit contexts**, for example `i : I ⊢ p i : A`. The student
   asked for this.
5. **Relate each idea to an MLTT analogue** (`J`, `transport`, `ap`, `l⁻¹ · p · r`).
6. **Explain any shorthand or labels.** The student was confused by an
   unexplained `[φ => \k. (w k).1]` and by the labels (S), (F), (T).
7. **Call the primitive `transport`, not `transp`.** The student asked for this.
8. **Make no changes to the code.** The student wants teaching, not plans or
   edits.
9. **Correct wrong answers gently and precisely**, then continue.

## Notation used so far

| Notation | Meaning |
|---|---|
| `i : I` | an interval variable. You may substitute `0`, `1`, another variable, or a De Morgan expression (`~i`, `i /\ j`, `i \/ j`). `I` is not a type: no pattern matching on `i`. |
| `t[r/i]` | substitution of `r` for `i` |
| line | a term with an interval variable free |
| `x = y`, `Path A x y` | the type of lines in `A` with ends `x` and `y` |
| `[ i = 0 => \k. l, i = 1 => \k. r ]` | a *system*: a list of `face => wall` entries |
| face | `i = 0` or `i = 1`. After substitution it is true, false, or still undetermined. In general a face can be a compound formula; this was only mentioned in passing. |
| wall | a line in a fresh variable `k`, written `\k. u` |
| `hcomp A [system] b` | `b` is the base (a line in `i`). The result is the lid. |
| `transport (\i. A) a` | `a : A[0/i]`, and the result is in `A[1/i]` |

The labels (S), (F), (T), (E) and (C) were coined in this session; they are
not standard names. They label the general `hcomp` rules (see Concept 9 below).

## Concepts covered, and how the student did

### 1. Interval variables. Understood.
The check was to substitute into `pair (g i) (h i)`, and to say whether `i` can
be case-split on. The student answered correctly, and added De Morgan
substitution and the "continuity" intuition.

### 2. Lines. Understood.
The student found the ends of `p (~i)` (`p 1`, `p 0`) and of `p (i /\ j)`
(`p 0`, `p j`).

The student asked whether a line is essentially a path. The answer given was:
a line is an open term, with `i` free in the context; a path is that term with
`i` abstracted, as an element of `x = y`. This is the same relationship as
between an open term and a λ-abstraction.

### 3. Path types. Understood.
- Introduction: `\i. t : x = y`, provided `t[0/i] ≡ x` and `t[1/i] ≡ y`.
- Elimination: `p r`, for an interval expression `r`.
- Computation: β, plus `p 0 ≡ x` and `p 1 ≡ y` **even when `p` is a variable**.

The student wrote `refl x := \i. x` and `sym p := \i. p (~i)` correctly.

### 4. Composition can't be defined. Understood, after a correction.
The student's first answer was "continuity would break". The correction: the
composite is continuous; what's missing is a way to split the interval and
rescale it (`if i ≤ 1/2`, `2i`).

### 5. `adjust`, in MLTT terms. Understood.
```
adjust : (p : x = y) -> (l : x = x') -> (r : y = y') -> x' = y'
```
This is `l⁻¹ · p · r`, and it is `hcomp` in one dimension. The student wrote
`trans p q := adjust p refl_x q`. An example of something else it gives
directly: `adjust (refl x) p q : y = z`, which is `p⁻¹ · q`.

### 6. `adjust` on lines. Understood.
- The base is `i : I ⊢ b : A`.
- The walls are `k : I ⊢ l : A` and `k : I ⊢ r : A`.
- Typing conditions: `l[0/k] ≡ b[0/i]` and `r[0/k] ≡ b[1/i]`.
- The result's ends are `l[1/k]` and `r[1/k]`.

For `trans`, the student identified `b = p i`, `l = x` and `r = q k`.

### 7. `hcomp` syntax. Understood.
The student wrote `hcomp A [ i = 0 => \k. x, i = 1 => \k. q k ] (p i)`, but
forgot the outer `\i.`, which turns the line into a path.

### 8. The boundary rule. Understood, after a correction.
The student first wrote `l[1/k]` for both ends. The corrections:
- `l` and `r` are placeholders, so instantiate them;
- the `i = 1` end uses `r`.

The student then asked how faces are interpreted after substitution. That led
to Concept 9.

### 9. The general `hcomp` rules. Understood.
- **(S) Substitution** goes into every part of the term: the type, the faces,
  the walls and the base. Rename `k` if needed to avoid capture.
- **(F) False face:** drop the entry.
- **(T) True face:** `hcomp A [..., φ => \k. u, ...] b ≡ u[1/k]`. If two faces
  are true at once, the typing rule has already made their walls agree there.
- **(E) Empty system:** **no general rule.** `hcomp A [ ] b` is *not*
  judgmentally equal to `b`, only path-equal to it (via `fill`). Making this
  hold for every type is called "regularity"; it isn't in CCHM or Cubical
  Agda. The kernel's `comp_data` does reduce it for regular data types, but
  that's a rule for those types only.
- **(C) Otherwise:** the term reduces by a rule for `A`'s type former, or is
  stuck.

The student asked whether an empty system means the result is `b[1/i]`. The
answer was no, as in (E).

The student said: "I think I understand the basic use of hcomp."

**An open check that was skipped:** for `p : x = y` and `q : x = z`, consider
`\i. hcomp A [ i = 0 => \k. p k, i = 1 => \k. q k ] x`. Check the walls
against the base, compute the ends, and give the type. The answer is `y = z`.
This is optional.

### 10. Lines of types. Understood.
- `i : I ⊢ A : Type`, for example `B (p i)`.
- `\i. B (p i) : B x = B y`, which is the analogue of `ap B p`.

The student got the ends of `B (p (~i))` (`B y`, `B x`) and of
`B x -> B (p i)` (`B x -> B x`, `B x -> B y`).

### 11. `transport`: typing. Mostly understood.
```
i : I ⊢ A : Type     a : A[0/i]
───────────────────────────────
 transport (\i. A) a : A[1/i]
```
`subst B p b := transport (\i. B (p i)) b`.

The student asked whether `transport` is an axiom. The answer: it is a
primitive with computation rules, like `J`, not a stuck postulate. It is
defined by cases on the line of types. In the student's `axiom`-and-`rule`
vocabulary it fits that shape, with two differences: its type mentions `I`,
and its rules must match on lines.

**A misconception that was corrected.** The student wrote
`transport (sym p) b`. But `sym p` is a path in `X`, not a line of types. The
correct answer is `transport (\i. B (p (~i))) b`. Recheck this early on.

### 12. How `transport` computes. Understood.
- `Nat`: `transport (\i. Nat) n ≡ n`, by `Nat`'s own rule, not a general one.
- Pairs: componentwise.
- Functions: the student derived this correctly:
  ```
  transport (\i. A -> B) f ≡ \a. transport (\i. B) (f (transport (\i. A[~i/i]) a))
  ```
- A caveat was given: dependent functions need `fill`, which comes later.

### 13. `transport` on path types uses `hcomp`. In progress.
For a fixed `A`:
```
transport (\i. Path A u v) p ≡ \j. hcomp A [ j = 0 => \k. u[k/i],
                                             j = 1 => \k. v[k/i] ] (p j)
```
The student asked whether this is an `i`-indexed family of paths. The answer:
it is an `i`-indexed family of path **types**. A family of *paths* (one at
each `i`) would be a square, which is what `fill` gives.

**The open check, which is where the session stopped:**
> Let `p : x = y` and `q : y = z`, all in `A`.
> 1. What line of path types does `transport` need, to turn `p` into a path `x = z`?
> 2. Apply the rule, and compare the result with your `trans p q`.

Expected answers:
1. `\i. Path A x (q i)`, also written `\i. x = q i`.
2. Here `u = x` and `v = q i`, so `u[k/i] = x` and `v[k/i] = q k`. The result is
   `\j. hcomp A [ j = 0 => \k. x, j = 1 => \k. q k ] (p j)`, which is
   `trans p q` with the variable renamed.

The lesson: **`trans` is `transport` in a family of path types, and this is
why `hcomp` must be a primitive.**

## Continuation lesson plan

Keep the format: one concept per message, then a check question. Get the
student's answer before moving on.

### Next: finish Concept 13
Ask the open check above. Then, optionally, ask for a variant: for `p : x = y`
and `l : x = x'`, what does `transport (\i. Path A (l i) y) p` compute to?
(Expected answer: the left end moved along `l`, a path `x' = y`.)

### Concept 14: `J` from `transport`
- Introduce `/\` as a "connection". For `p : x = y`, the line
  `\j. p (i /\ j)` is a path from `x` to `p i`.
- Check: what are its ends at `i = 0` and at `i = 1`? (Expected: the constant
  path `refl x`, and `p` itself.)
- Then present:
  ```
  J P d p := transport (\i. P (p i) (\j. p (i /\ j))) d
  ```
- Check: verify that the line of types runs from `P x (refl x)` to `P y p`.
- Point: `J` computes exactly when `transport` computes at the type `P`
  returns. So with a bare `axiom Nat` and no transport rule, `J` gets stuck.
  This connects back to the axiom-and-rule question.
- Note: `J P d (refl x)` is *not* judgmentally `d`, only path-equal to it.
  (That is `JRefl` in `cubical.tt`.)

### Concept 15: `fill`
- Motivation: `hcomp` gives only the lid, but proofs need the whole box.
- Shape: a line in `k` that is `b` at `k = 0`, the lid at `k = 1`, and the
  wall where a face holds.
- Definition, for the two-face case:
  ```
  fill: hcomp A [ i = 0 => \j. l[k /\ j / k],  i = 1 => \j. r[k /\ j / k],
                  k = 0 => \j. b ] b
  ```
  This needs a face on a *second* variable (`k = 0`). Introduce faces on
  several variables first, as a separate mini-concept with its own check.
- Check: compute its ends at `k = 0` and `k = 1`.
- Example: `rUnit : p = trans p refl` in `cubical.tt` is built from `fill`.

### Concept 16: `transport` for dependent types (needs `fill`)
- Dependent pairs: the second component must move along
  `\i. B (transportFill A a i)`, the whole trajectory of the first component,
  not just its endpoint.
- Optional: dependent functions work the same way.

### Concept 17: what a declared type owes
Now connect everything to the student's design question. A type declared with
`axiom` must provide:
- a `transport` rule per constructor, matched on the type's head with `i`
  free;
- an `hcomp` rule per constructor (or, for higher inductive types, treat
  `hcomp` as a value; see below).

New things the rule language would need:
- pattern variables that are *lines*, such as `?A i`;
- interval pattern variables, `?r : I`.

What cannot be a `rule`:
- the general rules (S), (F), (T), because they depend on whether a face is
  true, not on a syntactic pattern.

Suggested check: write the transport rules for an axiom-declared `List`.

### Concept 18: higher inductive types as axioms
- The circle: `axiom S1`, `axiom base`, `axiom loop : base = base`. Since a
  variable path's ends come from its type, `loop 0 ≡ base`.
- Eliminator rule: `rule S1elim ?P ?b ?l (loop ?r) := l r`.
- **The new check on rules.** Each rule must agree with what happens when its
  interval variables are set to `0` or `1`. A counterexample, where
  `seg : left = right`:
  ```
  rule f left := true;  rule f right := false;  rule f (seg ?r) := true;
  ```
  Now `f (seg 1)` reduces both to `false` and to `true`.
- `hcomp` as a value: `loop · loop` doesn't reduce, so it is a canonical form
  of `S1`, and every eliminator needs a rule that commutes it with `hcomp`.
- Check: verify that the `S1elim` rule passes the endpoint check.

### Later, only if asked
- `Glue` and univalence: why `transport` along `ua not` gives `false` from
  `true`.
- The combined operation `compose`, which this kernel uses (CCHM), compared
  with the `transport` plus `hcomp` split in Cubical Agda.
- Why some MLTT axioms, such as UIP and K, contradict univalence.
  `reflNotNot` in `cubical.tt` is an example.
