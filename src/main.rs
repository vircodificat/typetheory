mod ast;
mod builtins;
mod check;
mod glue;
mod interval;
mod kan;
mod lexer;

use lalrpop_util::lalrpop_mod;

lalrpop_mod!(pub tt);

use std::env;

use ast::Stmt;
use check::{Ctx, Env, Globals, Kernel};
use lalrpop_util::ParseError;

/// One-line rendering of a statement, for error messages.
fn stmt_header(stmt: &Stmt) -> String {
    match stmt {
        Stmt::Axiom { name, ty } => format!("axiom {name} : {ty}"),
        Stmt::Rule { name, patterns, rhs } => format!(
            "rule {} {} := {}",
            name,
            patterns.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(" "),
            rhs
        ),
        Stmt::Eval { term } => format!("eval {term}"),
        Stmt::Check { term, ty } => format!("check {term} : {ty}"),
        Stmt::Definition { name, ty, value } => format!("let {name} : {ty} := {value}"),
        Stmt::Panic => "panic".to_string(),
    }
}

/// 1-based (line, column) of a byte offset, counted in characters.
fn line_col(source: &str, offset: usize) -> (usize, usize) {
    let mut line = 1;
    let mut col = 1;
    for (i, ch) in source.char_indices() {
        if i >= offset {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// The byte offset a parse error is anchored at.
fn error_offset(e: &ParseError<usize, lexer::Token, lexer::LexicalError>) -> usize {
    match e {
        ParseError::InvalidToken { location } => *location,
        ParseError::UnrecognizedEof { location, .. } => *location,
        ParseError::UnrecognizedToken { token: (start, ..), .. } => *start,
        ParseError::ExtraToken { token: (start, ..) } => *start,
        ParseError::User { error } => error.span.0,
    }
}

/// A human-readable description of a parse error, without the raw byte
/// offsets (the `line:col` header and caret carry the location).
fn describe_error(e: &ParseError<usize, lexer::Token, lexer::LexicalError>) -> String {
    let fmt_expected = |list: &[String]| -> String {
        match list.len() {
            0 => String::new(),
            1 => format!("; expected {}", list[0]),
            _ => format!("; expected one of {}", list.join(", ")),
        }
    };
    match e {
        ParseError::InvalidToken { .. } => "invalid token".to_string(),
        ParseError::UnrecognizedToken { token: (_, tok, _), expected } => {
            format!("unrecognized token `{}`{}", tok, fmt_expected(expected))
        }
        ParseError::UnrecognizedEof { expected, .. } => {
            format!("unexpected end of input{}", fmt_expected(expected))
        }
        ParseError::ExtraToken { token: (_, tok, _), .. } => {
            format!("extra token `{}`", tok)
        }
        ParseError::User { error } => error.to_string(),
    }
}

/// Print a parse error with 1-based line:column, the offending source
/// line, and a caret under the offending token.
fn report_parse_error(path: &str, source: &str, e: &ParseError<usize, lexer::Token, lexer::LexicalError>) {
    let offset = error_offset(e).min(source.len());
    let (line, col) = line_col(source, offset);
    let line_start = source[..offset].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_end = line_start
        + source[line_start..]
            .find('\n')
            .unwrap_or(source.len() - line_start);
    let line_text = &source[line_start..line_end];
    let caret = " ".repeat(source[line_start..offset].chars().count());
    eprintln!("parse error in {path} at {line}:{col}:");
    eprintln!("{line_text}");
    eprintln!("{caret}^");
    eprintln!("{}", describe_error(e));
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(path) = args.first() else {
        eprintln!("usage: tt <file.tt> [term ...]");
        std::process::exit(2);
    };

    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            std::process::exit(2);
        }
    };

    let stmts = match tt::ProofParser::new().parse(lexer::Lexer::new(&source)) {
        Ok(stmts) => stmts,
        Err(e) => {
            report_parse_error(path, &source, &e);
            std::process::exit(1);
        }
    };

    // Elaborate: check each statement in order, growing the global context.
    let mut globals = Globals::with_builtins();
    let mut goals = Vec::new();
    for stmt in stmts {
        let header = stmt_header(&stmt);
        match check::elaborate(&mut globals, stmt, &mut goals) {
            Ok(msg) => println!("ok   {msg}"),
            Err(e) => {
                eprintln!("err  {header}:\n    {e}");
                std::process::exit(1);
            }
        }
    }

    // Report any goals left by hole terms in checked positions.
    {
        let k = Kernel::new(&globals);
        for (name, ty) in &goals {
            println!("goal ?{name} : {}", k.disp(ty));
        }
    }

    // Any further arguments are terms to typecheck and evaluate in the
    // final global context.
    for arg in &args[1..] {
        let term = match tt::TermParser::new().parse(lexer::Lexer::new(arg)) {
            Ok(term) => term,
            Err(e) => {
                report_parse_error(arg, arg, &e);
                std::process::exit(1);
            }
        };
        let k = Kernel::new(&globals);
        match k.infer(&Ctx::new(), &term) {
            Ok((t_e, ty)) => {
                let v = k.eval(&Env::default(), &t_e);
                println!("eval {term} : {}  ≡  {}", k.disp(&ty), k.nf(&v));
            }
            Err(e) => {
                eprintln!("error in `{arg}`: {e}");
                std::process::exit(1);
            }
        }
    }
}
