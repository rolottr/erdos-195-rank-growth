#!/usr/bin/env bash
# Second-kernel dry run (version 1.3.0): export the compared theorems of comparator.json from Challenge and from
# Solution, then replay them with con-ron and nanoda, two Lean 4 kernels independent of the one that elaborated
# the proofs.  Requires the toolchain of lean-toolchain and the build products of `bash verify.sh`
# (con-ron and nanoda ship inside it).  Output goes to .second-kernel/ (not tracked) or to $OUT_DIR.  Run on a
# compute host, one thread, under the memory cap you use for Lean.  Usage: bash scripts/second_kernel.sh
#
# Every step is checked and the script's exit status is non-zero if any expectation fails:
#   - both exports, con-ron (replay and compare) and nanoda must exit 0;
#   - con-ron must report that it accepted the declarations and must justify every theorem of
#     comparator.json by the solution; nanoda must report no typechecker errors;
#   - the negative control (the Challenge export, which rests on sorryAx, an axiom that is not
#     permitted) must be rejected with a non-zero exit code whose log names sorryAx as the reason.
set -u
cd "$(dirname "$0")/.."
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
# the real toolchain directory (elan puts proxies on PATH); con-ron and nanoda live in its bin/
TC="$(lake env lean --print-prefix 2>/dev/null)/bin"
[ -x "$TC/con-ron" ] || TC="$(dirname "$(command -v con-ron 2>/dev/null || command -v lean)")"
echo "toolchain bin: $TC"
OUT=${OUT_DIR:-.second-kernel}
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"     # absolute, so that the paths written into the nanoda configuration are valid
ulimit -s 1048576 2>/dev/null || true

status=0
# report LABEL RC WANT("zero"|"non-zero") LOG SECONDS
report() {
  local label=$1 rc=$2 want=$3 log=$4 secs=$5 verdict=OK
  if { [ "$want" = zero ] && [ "$rc" -ne 0 ]; } || { [ "$want" = non-zero ] && [ "$rc" -eq 0 ]; }; then
    verdict=FAILED
    status=1
  fi
  if [ "$rc" -eq 0 ]; then first_last=tail; else first_last=head; fi
  echo "$label: exit $rc, expected $want, $verdict, $secs s :: $($first_last -n 2 "$log" | tr '\n' ' ')"
}
# expect LABEL DESCRIPTION CONDITION (a command run in a subshell); records a failure if it fails
expect() {
  local label=$1 what=$2; shift 2
  if "$@" > /dev/null 2>&1; then
    echo "$label: $what: OK"
  else
    echo "$label: $what: FAILED"
    status=1
  fi
}

PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk
Char optParam autoParam semiOutParam outParam"
THMS="$(python3 -c "import json; print(' '.join(json.load(open('comparator.json'))['theorem_names']))")"
NTHM="$(python3 -c "import json; print(len(json.load(open('comparator.json'))['theorem_names']))")"
TARGETS="Quot Quot.mk Quot.lift Quot.ind $THMS propext Quot.sound Classical.choice $PRIM"

for mod in Solution Challenge; do
  s=$SECONDS
  lake env leanexport "$mod" -- $TARGETS > "$OUT/$mod.ndjson" 2> "$OUT/export_$mod.err"
  rc=$?
  report "export $mod" "$rc" zero "$OUT/export_$mod.err" "$((SECONDS - s))"
  echo "  $mod.ndjson: $(wc -c < "$OUT/$mod.ndjson") bytes"
  expect "export $mod" "export is non-empty" test -s "$OUT/$mod.ndjson"
done

s=$SECONDS
"$TC/con-ron" --jobs=1 --verified "$OUT/Solution.ndjson" > "$OUT/con_ron_solution.log" 2>&1
rc=$?
report "con-ron Solution (--verified)" "$rc" zero "$OUT/con_ron_solution.log" "$((SECONDS - s))"
expect "con-ron Solution" "reports accepted declarations" grep -q "accepted" "$OUT/con_ron_solution.log"

s=$SECONDS
"$TC/con-ron" --jobs=1 --verified --compare "$OUT/Challenge.ndjson" "$OUT/Solution.ndjson" \
  > "$OUT/con_ron_compare.log" 2>&1
rc=$?
report "con-ron compare Challenge/Solution (--verified)" "$rc" zero "$OUT/con_ron_compare.log" "$((SECONDS - s))"
expect "con-ron compare" "reports accepted declarations" grep -q "accepted" "$OUT/con_ron_compare.log"
for t in $THMS; do
  expect "con-ron compare" "theorem $t justified by the solution" \
    grep -q "theorem $t justified by the solution" "$OUT/con_ron_compare.log"
done
# Count the per-theorem lines only: the summary line ("N axioms justified by the solution")
# contains the same words and must not be counted.
justified="$(grep -cE "^con-ron: theorem [^[:space:]]+ justified by the solution$" \
  "$OUT/con_ron_compare.log" || true)"
expect "con-ron compare" "one justified line per compared theorem ($justified of $NTHM)" \
  test "$justified" -eq "$NTHM"

cat > "$OUT/nanoda_solution.json" <<JSON
{"use_stdin": false, "export_file_path": "$OUT/Solution.ndjson",
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
 "unpermitted_axiom_hard_error": true, "num_threads": 1,
 "print_success_message": true,
 "nat_extension": true, "string_extension": true}
JSON
s=$SECONDS
"$TC/nanoda_bin" "$OUT/nanoda_solution.json" > "$OUT/nanoda_solution.log" 2>&1
rc=$?
report "nanoda Solution" "$rc" zero "$OUT/nanoda_solution.log" "$((SECONDS - s))"
expect "nanoda Solution" "reports no typechecker errors" grep -q "no typechecker errors" "$OUT/nanoda_solution.log"
expect "nanoda Solution" "reports no unpermitted axiom" grep -qv "unpermitted axiom" "$OUT/nanoda_solution.log"

# Negative control: the Challenge export rests on sorryAx, which is not a permitted axiom, so the
# same configuration must reject it (otherwise the exit code 0 above would mean nothing).
sed "s|$OUT/Solution.ndjson|$OUT/Challenge.ndjson|" "$OUT/nanoda_solution.json" > "$OUT/nanoda_challenge.json"
s=$SECONDS
"$TC/nanoda_bin" "$OUT/nanoda_challenge.json" > "$OUT/nanoda_challenge.log" 2>&1
rc=$?
report "nanoda negative control (Challenge export, sorryAx not permitted)" "$rc" non-zero \
  "$OUT/nanoda_challenge.log" "$((SECONDS - s))"
# the non-zero exit must be the axiom check itself: nanoda names sorryAx, the axiom the Challenge export rests on
expect "nanoda negative control" "names the unpermitted axiom sorryAx as the reason" \
  grep -q 'unpermitted axiom "sorryAx"' "$OUT/nanoda_challenge.log"

if [ "$status" -eq 0 ]; then
  echo "SECOND KERNEL DRY RUN: PASS"
else
  echo "SECOND KERNEL DRY RUN: FAIL"
fi
exit "$status"
