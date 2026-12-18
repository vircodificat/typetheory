//! Token definitions for tt, derived from the token list in tt.grammar.
//! Keyword tokens are declared before `Ident` so that exact keyword spellings
//! win over the identifier regex (logos prefers earlier variants on ties,
//! and always prefers longer matches, so `let` is a keyword but `letx` is an Ident).

use logos::Logos;

#[derive(Logos, Debug, Clone, PartialEq)]
pub enum Token {
    #[token("axiom")]
    Axiom,
    #[token("forall")]
    Forall,
    #[token("exists")]
    Exists,
    #[token("let")]
    Let,
    #[token("in")]
    In,
    #[token("rule")]
    Rule,
    #[token("eval")]
    Eval,
    #[token("check")]
    Check,
    #[token("panic")]
    Panic,
    #[token("Type")]
    Type,
    #[token(":=")]
    Assign,
    #[token("->")]
    Arrow,
    #[token("|->")]
    MapsTo,
    #[token("\\/")]
    FaceOr,
    #[token("/\\")]
    FaceAnd,
    #[token("0")]
    Zero,
    #[token("1")]
    One,
    #[token(":")]
    Colon,
    #[token(";")]
    Semi,
    #[token(".")]
    Dot,
    #[token("=")]
    Eq,
    #[token(",")]
    Comma,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBrack,
    #[token("]")]
    RBrack,
    #[token("\\")]
    Lambda,
    #[token("?")]
    Question,
    #[regex("[A-Za-z_][A-Za-z0-9_']*", |lex| lex.slice().to_owned())]
    Ident(String),

    /// Whitespace: never surfaced; the lexer skips past it internally.
    #[regex(r"[ \t\r\n]+", logos::skip)]
    Whitespace,

    /// `//` line comment: runs to end of line, skipped like whitespace.
    #[regex(r"//[^\n\r]*", logos::skip, allow_greedy = true)]
    Comment,
}

impl std::fmt::Display for Token {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Token::Axiom => f.write_str("axiom"),
            Token::Forall => f.write_str("forall"),
            Token::Exists => f.write_str("exists"),
            Token::Let => f.write_str("let"),
            Token::In => f.write_str("in"),
            Token::Rule => f.write_str("rule"),
            Token::Eval => f.write_str("eval"),
            Token::Check => f.write_str("check"),
            Token::Panic => f.write_str("panic"),
            Token::Type => f.write_str("Type"),
            Token::Assign => f.write_str(":="),
            Token::Arrow => f.write_str("->"),
            Token::MapsTo => f.write_str("|->"),
            Token::FaceOr => f.write_str("\\/"),
            Token::FaceAnd => f.write_str("/\\"),
            Token::Zero => f.write_str("0"),
            Token::One => f.write_str("1"),
            Token::Colon => f.write_str(":"),
            Token::Semi => f.write_str(";"),
            Token::Dot => f.write_str("."),
            Token::Eq => f.write_str("="),
            Token::Comma => f.write_str(","),
            Token::LParen => f.write_str("("),
            Token::RParen => f.write_str(")"),
            Token::LBrack => f.write_str("["),
            Token::RBrack => f.write_str("]"),
            Token::Lambda => f.write_str("\\"),
            Token::Question => f.write_str("?"),
            Token::Ident(s) => f.write_str(s),
            Token::Whitespace => f.write_str("whitespace"),
            Token::Comment => f.write_str("comment"),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LexicalError {
    pub span: (usize, usize),
}

impl std::fmt::Display for LexicalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "lexical error at byte offset {}", self.span.0)
    }
}

impl std::error::Error for LexicalError {}

/// Adapter turning a logos lexer into the
/// `Result<(start, Token, end), LexicalError>` stream lalrpop expects.
/// Whitespace is skipped by logos (`logos::skip`).
pub struct Lexer<'input> {
    inner: logos::Lexer<'input, Token>,
}

impl<'input> Lexer<'input> {
    pub fn new(source: &'input str) -> Self {
        Self {
            inner: Token::lexer(source),
        }
    }
}

impl<'input> Iterator for Lexer<'input> {
    type Item = Result<(usize, Token, usize), LexicalError>;

    fn next(&mut self) -> Option<Self::Item> {
        let tok = match self.inner.next()? {
            Ok(tok) => tok,
            Err(()) => {
                let span = self.inner.span();
                return Some(Err(LexicalError {
                    span: (span.start, span.end),
                }));
            }
        };
        let span = self.inner.span();
        Some(Ok((span.start, tok, span.end)))
    }
}
