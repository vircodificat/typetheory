# tt-nvim

Basic syntax highlighting for the [tt](../AGENTS.md) type theory language
(`*.tt` files), derived from `tt.grammar`.

## Supported constructs

- `//` line comments
- Statement keywords: `axiom`, `rule`, `eval`, `check`
- Binder keywords: `let`, `in`, `forall`, `exists`
- `Type`
- Meta variables (`?P`, `?w`, ...)
- Lambda `\x.`
- Punctuation: `:= -> : ; = . ( ) [ ] ,`

## Installation

Symlink or copy this directory into your nvim config / plugin path, e.g.:

```sh
ln -s "$PWD/nvim" ~/.config/nvim/pack/tt/start/tt-nvim
```

(or use your plugin manager pointing at the `nvim/` directory of this repo).

Files ending in `.tt` are detected automatically via `ftdetect/tt.vim`.
