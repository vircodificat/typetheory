mod ast;
mod lexer;

use lalrpop_util::lalrpop_mod;

lalrpop_mod!(pub tt);

use std::env;

fn main() {
    let Some(path) = env::args().nth(1) else {
        eprintln!("usage: tt <file>");
        std::process::exit(2);
    };

    let source = match std::fs::read_to_string(&path) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            std::process::exit(2);
        }
    };

    let lexer = lexer::Lexer::new(&source);
    match tt::ProofParser::new().parse(lexer) {
        Ok(stmts) => {
            println!("parsed {} statement(s) from {path}", stmts.len());
            for stmt in &stmts {
                println!("{stmt:#?}");
            }
        }
        Err(e) => {
            eprintln!("parse error in {path}:\n{e}");
            std::process::exit(1);
        }
    }
}
