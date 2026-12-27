//! Canonical formatter for flat clause-based Zork contracts.
//!
//! Normalizes line endings, trailing whitespace, leading tabs (to 2 spaces),
//! and excessive blank lines while preserving comments and verifying that
//! syntactically valid sources still parse cleanly after formatting.

pub fn format_source(source: &str) -> String {
    let was_valid = zork_syntax::parse_source(source).is_ok();
    let normalized = normalize_lines(source);
    if was_valid && zork_syntax::parse_source(&normalized).is_err() {
        // Never emit a formatting transformation that breaks a previously valid AST.
        return normalize_whitespace_only(source);
    }
    normalized
}

fn normalize_whitespace_only(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    for line in source.lines() {
        out.push_str(line.trim_end());
        out.push('\n');
    }
    out
}

fn normalize_lines(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut consecutive_blanks = 0usize;
    let mut saw_content = false;

    for raw_line in source.lines() {
        let trimmed_end = raw_line.trim_end();
        if trimmed_end.is_empty() {
            if saw_content {
                consecutive_blanks += 1;
                if consecutive_blanks == 1 {
                    out.push('\n');
                }
            }
            continue;
        }
        saw_content = true;
        consecutive_blanks = 0;

        // Normalize leading tabs to 2 spaces while preserving spaces and comments.
        let mut chars = trimmed_end.chars();
        while let Some(ch) = chars.next() {
            if ch == '\t' {
                out.push_str("  ");
            } else if ch == ' ' {
                out.push(' ');
            } else {
                out.push(ch);
                out.push_str(chars.as_str());
                break;
            }
        }
        out.push('\n');
    }

    // Avoid leaving a trailing blank line before EOF.
    while out.ends_with("\n\n") {
        out.pop();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::format_source;

    #[test]
    fn normalizes_crlf_line_endings() {
        let input = "contract Token\r\n  version 1\r\n  entity State\r\n    supply: u128\r\n";
        let expected = "contract Token\n  version 1\n  entity State\n    supply: u128\n";
        assert_eq!(format_source(input), expected);
    }

    #[test]
    fn strips_trailing_whitespace_preserving_indentation() {
        let input = "contract Token   \n  version 1\t \n  entity State  \t\n    supply: u128   ";
        let expected = "contract Token\n  version 1\n  entity State\n    supply: u128\n";
        assert_eq!(format_source(input), expected);
    }

    #[test]
    fn collapses_excess_blank_lines_and_normalizes_tabs() {
        let input = "\n\ncontract Token\n\tversion 1\n\n\n\t# comment\n\tentity State\n\t\tsupply: u128\n\n\n";
        let expected = "contract Token\n  version 1\n\n  # comment\n  entity State\n    supply: u128\n";
        assert_eq!(format_source(input), expected);
    }

    #[test]
    fn preserves_valid_ast_with_match_and_bitwise_ops() {
        let input = "contract Bits\n  version 1\n  enum Status\n    Open\n    Closed\n\n\n  action calc(x: u64) -> u64\n    by anyone\n    does\n      let mut out = (x & 7) | (x << 1)\n      match Status::Open\n        Status::Open ->\n          out = out ^ 1\n        _ ->\n          out = ~out\n      return out\n";
        let formatted = format_source(input);
        assert!(zork_syntax::parse_source(&formatted).is_ok());
        assert_eq!(format_source(&formatted), formatted);
    }

    #[test]
    fn formatting_is_idempotent() {
        let samples = [
            "",
            "contract A\r\n  version 1  \r\n",
            "contract B\n  entity S\n    x: u64\n",
            "  \t \r\n\ncontract C\n  action f()   \n    by anyone\t\n    does\n      return",
        ];
        for sample in samples {
            let once = format_source(sample);
            let twice = format_source(&once);
            assert_eq!(once, twice, "format_source should be idempotent for {:?}", sample);
        }
    }
}
