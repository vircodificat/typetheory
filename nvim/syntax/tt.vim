" Vim syntax file
" Language:     tt (Type Theory)
" Maintainer:   tt project
" Grammar:      see tt.grammar at the repository root
"
" Covers the productions of tt.grammar:
"   Stmt     := Axiom | Rule | Eval | Check | Definition
"   Annot    := ":" Term
"   Term     := "\x. T" | "let x = T in T" | "forall x. T" | "exists x. T"
"             |  T "->" T | T "\/" T | T "/\" T | T "=" T | "T1 T2 ..." | atoms
"   TermAtom := Ident | "?" Ident | "Type" | "0" | "1" | "[]" | "[T |-> T, ...]"
"             |  "[T, T]" | "(T)"

if exists("b:current_syntax")
    finish
endif

" --- Comments ---------------------------------------------------------------
syn match ttComment "//.*$" contains=@NoSpell

" --- Statement keywords -----------------------------------------------------
syn keyword ttKeyword axiom rule eval check

" --- Term binder keywords ---------------------------------------------------
syn keyword ttBinderKw let in forall exists

" --- Type (colored like identifiers) ----------------------------------------
syn keyword ttType Type

" --- Built-in constants (IUniv, SSet, the interval, paths, Sigma) ------------
" `I` is deliberately absent: it highlights as a plain identifier.
syn keyword ttBuiltin IUniv SSet i0 i1 neg min max PathP first second
syn match ttBuiltin "\<[01]\>"

" --- Meta variables ( TermAtom := "?" Ident ) -------------------------------
syn match ttMetaVar "?\a\w*"

" --- Lambda backslash ( TermBinder := "\" Ident Annot? "." Term ) -----------
syn match ttLambda "\\\ze\s*\a"

" --- Identifiers (green in most themes; distinct from the purple keywords) --
syn match ttIdent "\a\w*"

" --- Punctuation ( :=  |->  ->  \/  /\  :  ;  =  .  ( ) [ ] , ) --------------
syn match ttPunct ":=\||->\|->\|\\/\|/\\\|[:;.()\[\],=]"

" --- Highlight links ---------------------------------------------------------
hi def link ttComment  Comment
hi def link ttKeyword  Statement
hi def link ttBinderKw Statement
hi def link ttType     String      " same as identifiers
hi def link ttBuiltin  Statement   " purple in tokyonight
hi def link ttMetaVar  WarningMsg  " yellow in tokyonight
hi def link ttLambda   Statement   " purple in tokyonight
hi def link ttIdent    String
hi def link ttPunct    Delimiter

let b:current_syntax = "tt"
