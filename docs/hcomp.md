What hcomp does

1. The problem: paths are functions, and functions can't be glued together

In cubical type theory a path p : x = y is a function from the interval: p : I -> A, with p 0 ≡ x and p 1 ≡ y. That makes a lot of things
free:

```
  refl x   := \i. x
  sym p    := \i. p (~i)
  ap f p   := \i. f (p i)
  funext h := \i x. h x i
```

Now try composition. You have p : x = y and q : y = z and want x = z. The obvious move is "run p on the first half of the interval, then q
on the second half":

```
  trans p q := \i. if i < 1/2 then p (2i) else q (2i - 1)     -- NOT allowed
```

You can't write this. I is not a data type, so you can't case-split on i, compare it, or double it. The only operations on I are 0, 1, ~, /\
and \/. None of them can split a line into two halves.

So composition can't be defined. It has to be a primitive, and hcomp is that primitive.

2. The idea in one dimension: "adjust the endpoints of a path"

Instead of making trans itself the primitive, cubical type theory takes a slightly more general operation. Here it is with an MLTT-style
type:

```
  adjust : (p : x = y) -> (l : x = x') -> (r : y = y') -> x' = y'
```

It takes the path p and drags its left endpoint along l and its right endpoint along r:

```
       x' ............> y'          result: adjust p l r
       ^                ^
     l |                | r
       |                |
       x ------------>  y
              p
```

In MLTT you'd define this with J as l⁻¹ · p · r. There's nothing mysterious about it.

trans is the special case where the left endpoint doesn't move:

```
  trans p q := adjust p (refl x) q        -- left end stays at x, right end moves along q
```

In one dimension, that is all hcomp is.

3. Reading the syntax

Here is the same thing in hcomp syntax:

```
  trans p q := \i. hcomp A [ i = 0 => \k. x,      -- l: left end stays put
                             i = 1 => \k. q k ]   -- r: right end moves along q
                           (p i)                  -- the path being adjusted
```

How it maps onto adjust:

- (p i) is the path being adjusted. It's written with i free, so it is the path as a term.
- "Left endpoint" is "where i = 0" and "right endpoint" is "where i = 1". The system [i = 0 => ..., i = 1 => ...] says how each end moves.
- k is a new interval variable for the direction an endpoint moves in. \k. q k means: as k goes from 0 to 1, the right end travels along q.
- The output is again a term with i free, so it is a path. At i = 0 it is judgmentally x, the end of the left wall. At i = 1 it is
  judgmentally z, the end of the right wall. That's why it typechecks as x = z.

The typing side condition matches adjust's type: each wall must start where the base path is. Here x ≡ p 0 and q 0 ≡ y ≡ p 1.

4. Two details that confuse everyone at first

Why the refl wall? Any face you don't list is left free. If you omit i = 0 => \k. x, the result's left end is no longer judgmentally x. It's
merely something path-equal to x. Listing a face pins the result there to the wall's endpoint. So refl walls are how you say "this end
doesn't move, and I want that to hold judgmentally."

The simplest case, with no i at all. hcomp A [1 => \k. u k] a has a wall that covers everything, so the result is just u 1. That's the rule
"on a listed face, the answer is the wall's endpoint", applied where the face is everywhere.

5. Why not just make trans the primitive?

The same "adjust the boundary" idea works in every dimension, and higher dimensions are where you need it:

┌───────┬──────────────────┬─────────────────────────────────────────┐
│       │ the base is a... │ the walls adjust its...                 │
├───────┼──────────────────┼─────────────────────────────────────────┤
│ 1 dim │ path p i         │ two endpoints (i = 0, i = 1)            │
├───────┼──────────────────┼─────────────────────────────────────────┤
│ 2 dim │ square s i j     │ four sides (i = 0, i = 1, j = 0, j = 1) │
├───────┼──────────────────┼─────────────────────────────────────────┤
│ n dim │ n-cube           │ any chosen sides                        │
└───────┴──────────────────┴─────────────────────────────────────────┘

In MLTT you get all of these, along with their coherence laws, from repeated uses of J. In cubical type theory, a single operation covers
every dimension, because "the base" and "the walls" are just terms with more free interval variables. The rCancel proof in cubical.tt is an
example: it is a two-dimensional hcomp with walls on several sides at once.

6. How it computes

Like every primitive here, hcomp is defined by cases on the type. You'd expect most of the cases:

```
  -- functions: pointwise
  hcomp (A -> B) [φ => \k. f k] g   ≡  \a. hcomp B [φ => \k. f k a] (g a)

  -- pairs: componentwise
  hcomp (A × B) [φ => \k. w k] p    ≡  [hcomp A [φ => \k. (w k).1] p.1,
                                        hcomp B [φ => \k. (w k).2] p.2]

  -- Nat: walls and base all `succ`: go under it
  hcomp Nat [φ => \k. succ (u k)] (succ n)  ≡  succ (hcomp Nat [φ => \k. u k] n)
```

The function case is "compose paths of functions by composing pointwise", which is just funext of the pointwise compositions.

Summary

hcomp is l⁻¹ · p · r from MLTT, written with a judgmental boundary and generalized to cubes of any dimension. It has to be primitive because
the interval can't be split in half, and it computes on each type by structure.

