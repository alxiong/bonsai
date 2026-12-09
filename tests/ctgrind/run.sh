#!/usr/bin/env bash
# The constant-time check of src/ctgrind.rs under valgrind memcheck.
#
#   tests/ctgrind/run.sh                 # both tests: regular_key and custody_key
#   tests/ctgrind/run.sh regular_key     # one test
#
# Builds the unit tests with the release profile, as consumers build the signer, plus debug
# information so that the suppressions can name source lines. Runs each test under memcheck with
# the suppressions of declassify.supp, and fails if memcheck reports an error that no suppression
# allows, or if a suppression matched a different number of times than the test counts.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
cd "$repo"

fail() {
  echo "ctgrind: $*" >&2
  exit 1
}

tests=("$@")
[ ${#tests[@]} -gt 0 ] || tests=(regular_key custody_key)
command -v valgrind > /dev/null || fail "valgrind is not installed"

export CARGO_PROFILE_RELEASE_DEBUG=true
build="$(cargo test --locked --release --lib --no-run 2>&1)" || {
  echo "$build" >&2
  fail "the build failed"
}
binary="$(sed -n 's/^ *Executable unittests src\/lib.rs (\(.*\))$/\1/p' <<< "$build")"
[ -x "$binary" ] || fail "no unit test binary in the cargo output"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for test in "${tests[@]}"; do
  log="$work/$test.log"
  out="$work/$test.out"
  start=$SECONDS
  status=0
  valgrind --tool=memcheck --error-exitcode=1 -v --suppressions="$here/declassify.supp" \
    --log-file="$log" "$binary" --exact "ctgrind::$test" --include-ignored --nocapture \
    --test-threads=1 > "$out" 2>&1 || status=$?
  if [ "$status" -ne 0 ] || ! grep -q '^test result: ok. 1 passed' "$out"; then
    cat "$out"
    grep -v '^--' "$log" >&2
    fail "$test failed under memcheck"
  fi
  grep 'ERROR SUMMARY' "$log" | head -n 1
  # Each suppression declassifies one branch per test that the harness counts.
  for name in rejected-randomizer digit-hash-outcome; do
    counted="$(sed -n "s/.*ctgrind: $name \([0-9]*\)$/\1/p" "$out")"
    matched="$(sed -n "s/^--[0-9]*-- used_suppression: *\([0-9]*\) $name .*/\1/p" "$log" | head -n 1)"
    [ -n "$counted" ] || fail "$test printed no count for $name"
    echo "$test: $name: $counted tests, ${matched:-0} suppressed branches"
    [ "$counted" = "${matched:-0}" ] || fail "$test: $name matched ${matched:-0} times, expected $counted"
  done
  echo "$test: passed in $((SECONDS - start)) s"
done
