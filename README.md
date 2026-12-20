# tt — Type Theory

`tt` is a small proof checker for a Martin-Löf style dependent type theory,
with cubical features added on top. It is written in Rust. A `.tt` file is a
list of statements. The kernel checks them in order and prints the result of
each one.

Features:

- Dependent functions (`forall`) and dependent pairs (`exists`), with eta
  conversion
- Cumulative sorts: `Type`, `IUniv` and `SSet`
- User-declared constants (`axiom`) with computation rules (`rule`)
- The De Morgan interval `I` (`0`, `1`, `neg`, `min`, `max`)
- Paths: `a = b` and dependent `PathP`
- Faces (`i = 0`, `/\`, `\/`) and systems `[phi |-> u, ...]`
- Kan operations: `transp` and `hcomp`
- Higher inductive types (e.g. `S1`, propositional truncation, set quotients)
- `Glue` types, so univalence (`ua`) is a definition and computes
- Named holes (`?x`) that are reported as open goals

## Building and running

```sh
cargo build
cargo run -- example.tt
```

Usage:

```
tt <file.tt> [term ...]
```

Any extra arguments are parsed as terms. Each one is typechecked and
evaluated in the global context left by the file:

```sh
$ cargo run -q -- example.tt 'plus two two'
...
eval plus two two : Nat  ≡  succ (succ (succ (succ zero)))
```

If a statement passes, it prints a line starting with `ok`. The first
failing statement prints `err` with a message, and `tt` exits with status 1:

```
err  let bad : zero = succ zero := \ i . zero:
    path endpoint mismatch at 1: expected `succ zero`, found `zero`
```

## The language

### Statements

| Statement                 | Meaning                                              |
|---------------------------|------------------------------------------------------|
| `axiom c : T;`            | Declare a constant `c` of type `T`                   |
| `rule c p1 ... pn := t;`  | Add a computation rule for `c`; `?x` binds in patterns |
| `let x : T := t;`         | Define `x` after checking `t : T`                    |
| `check t : T;`            | Check `t : T` without adding anything to the context |
| `eval t;`                 | Infer the type of `t` and print its normal form      |
| `panic;`                  | Fail on purpose                                      |

Line comments start with `//`.

### Terms

```
\x. t         \x : A. t           lambda
let x := v in t                   local definition
forall x : A. B      A -> B       dependent / non-dependent function type
exists x : A. B                   dependent pair type
[a, b]                            pair (projections: first, second)
a = b                             path type
(t : T)                           type ascription
?x                                named hole
Type                              universe
0  1                              interval endpoints
i = 0    phi /\ psi    phi \/ psi faces
[phi |-> u, psi |-> v]   []       systems
```

Binding strength, tightest first: application, `=`, `/\`, `\/`, `->`.
Binders reach as far right as they can.

### Example

```
axiom Nat  : Type;
axiom zero : Nat;
axiom succ : Nat -> Nat;
axiom rec  : forall A : Type. A -> (A -> A) -> Nat -> A;
rule  rec ?A ?z ?s zero      := z;
rule  rec ?A ?z ?s (succ ?n) := s (rec A z s n);

let plus : Nat -> Nat -> Nat := \m. \n. rec Nat m succ n;
let two  : Nat := succ (succ zero);
eval plus two two;   // => succ (succ (succ (succ zero)))

let refl : forall A : Type. forall a : A. a = a := \A. \a. \i. a;
let sym  : forall A : Type. forall x : A. forall y : A. x = y -> y = x :=
    \A. \x. \y. \p. \i. p (neg i);
```

### Built-ins

| Name     | Type                                                      |
|----------|-----------------------------------------------------------|
| `I`      | `IUniv`                                                   |
| `neg`    | `I -> I`                                                  |
| `min`, `max` | `I -> I -> I`                                         |
| `PathP`  | `forall A : I -> Type. A 0 -> A 1 -> Type`                |
| `transp` | `forall A : I -> Type. forall phi : I. A 0 -> A 1`        |
| `hcomp`  | `forall A : Type. forall phi : I. (I -> A) -> A -> A`      |
| `first`, `second` | projections out of `exists`                      |
| `Glue`, `glue`, `unglue` | Glue types, defined over an equivalence    |

## Examples and tutorials

- `example.tt`: a tour of the basic theory (naturals, equality, W and M types)
- `examples/stage_N.tt`: one file per kernel stage
- `examples/*_fail_*.tt`: programs the checker must reject. The first line,
  `// expect: <text>`, gives part of the expected error.
- Tutorials you can run:
  - `examples/tutorial_faces.tt`: faces and systems
  - `examples/tutorial_hcomp.tt`: homogeneous composition
  - `examples/tutorial_hits.tt`: higher inductive types
  - `examples/tutorial_univalence.tt`: Glue and univalence

## Testing

```sh
make test        # cargo test + tests/run_examples.sh
make examples    # only the example suite
```

`tests/run_examples.sh` checks three things. Every passing example must
typecheck. Each `eval` line with a `// => expected` comment must print that
normal form. Every `_fail_` example must fail with a kernel error (not a
parse error) that contains the expected text.

## Layout

```
src/main.rs       CLI: parse, elaborate statements, report goals, eval extra args
src/lexer.rs      logos lexer
src/tt.lalrpop    LALRPOP grammar
src/ast.rs        surface syntax
src/check.rs      typechecker, evaluator, conversion, rules
src/builtins.rs   built-in constants and their types
src/interval.rs   De Morgan interval and faces
src/kan.rs        transp and hcomp
src/glue.rs       Glue types
tt.grammar        reference grammar
nvim/             Neovim syntax highlighting (see nvim/README.md)
papers/           background papers on cubical type theory
PLAN_*.md         design notes for each stage
```
