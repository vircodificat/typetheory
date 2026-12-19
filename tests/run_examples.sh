#!/usr/bin/env bash
# example.tt, examples/stage_*.tt and examples/tutorial_*.tt must pass
# (and match `// =>` eval expectations); examples/*_fail_*.tt must fail with
# a kernel error containing the text after `// expect: ` on their first line.
set -u
cd "$(dirname "$0")/.."
cargo build --quiet || exit 1
TT=target/debug/tt
bad=0
report() { echo "FAIL $1: $2"; bad=1; }

for f in example.tt examples/stage_[0-9]*.tt examples/tutorial_*.tt; do
  case "$f" in *_fail_*) continue ;; esac
  out=$("$TT" "$f" 2>&1) || { report "$f" "exited non-zero"; echo "$out" | tail -5; continue; }
  # One entry per `eval` line: the text after `// => `, or empty.
  mapfile -t want < <(awk '/^eval /{ if (match($0, /\/\/ => /)) print substr($0, RSTART+6); else print "" }' "$f")
  mapfile -t got  < <(printf '%s\n' "$out" | awk -F '  ≡  ' '/^ok   eval /{ print $2 }')
  for k in "${!want[@]}"; do
    [ -z "${want[$k]}" ] && continue
    [ "${want[$k]}" = "${got[$k]:-}" ] || report "$f" "eval #$((k+1)): want '${want[$k]}', got '${got[$k]:-}'"
  done
done

for f in examples/*_fail_*.tt; do
  [ -e "$f" ] || continue
  expect=$(sed -n '1s|^// expect: ||p' "$f")
  err=$("$TT" "$f" 2>&1 >/dev/null); code=$?
  if [ $code -eq 0 ]; then report "$f" "unexpectedly passed"
  elif grep -q '^parse error' <<<"$err"; then report "$f" "parse error, not a kernel error"
  elif [ -n "$expect" ] && ! grep -qF -- "$expect" <<<"$err"; then report "$f" "missing '$expect' in: $err"
  fi
done

[ $bad -eq 0 ] && echo "all examples ok"
exit $bad
