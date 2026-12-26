#!/usr/bin/env bash
# End-to-end verification of this repository from a clean clone (Lean 4 v4.37.0, Mathlib v4.37.0).
#   1. textual statement checks (definitions copied word for word from the stored upstream files, identical
#      statements, formalization.yaml generated from the Lean files, no banned construct)
#   2. the Lean build (zero errors; the only warnings are the statement holes of Challenge.lean)
#   3. Challenge.lean elaborates with exactly the compared statements as `sorry`, nothing else
#   4. the Lean gate: build, pinned packages, leanchecker kernel replay of the eight local modules behind Solution.lean, out-of-band axiom audit
#   5. the registry comparator on Challenge / Solution
#   6. exact-arithmetic replay of the paper certificates (not in Lean) and the data checksums
# The second kernels (con-ron, nanoda) are run separately: bash scripts/second_kernel.sh.
# Ends with the single line VERIFY_OK, or exits non-zero with VERIFY_FAILED.
#
# Usage: ./verify.sh          full run
#        ./verify.sh --quick  skip the verifiers' self-tests (saves about 75 s)
set -euo pipefail

cd "$(dirname "$0")"

QUICK=0
[ "${1:-}" = "--quick" ] && QUICK=1

fail() { echo "verify.sh: $*" >&2; echo "VERIFY_FAILED"; exit 1; }
trap 'echo "VERIFY_FAILED"' ERR

command -v lake >/dev/null 2>&1 || fail "lake not found (install elan: https://lean-lang.org/install/)"
PY="$(command -v python3 || true)"
[ -n "$PY" ] || fail "python3 not found"
export PYTHONDONTWRITEBYTECODE=1
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "== 1. Statements: definitions copied word for word (against the stored upstream files), identical statements, no banned construct"
"$PY" -B scripts/verify_statements.py
"$PY" -B scripts/gen_formalization.py --check

echo "== 2. Lean toolchain and Mathlib build"
if [ ! -d .lake/packages/mathlib/.lake/build ]; then
  echo "Mathlib not present: fetching the prebuilt Mathlib cache (lake exe cache get)"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi
[ "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.0" ] || fail "lean-toolchain is not v4.37.0"
[ "$(cat .lake/packages/mathlib/lean-toolchain)" = "$(cat lean-toolchain)" ] || fail "Mathlib toolchain differs from lean-toolchain"
# one build; its output is shown without the statement holes of Challenge.lean, which are counted below
SORRY_RE='^warning: Challenge\.lean:[0-9]+:[0-9]+: declaration uses `sorry`$'
echo "building (lake build, LEAN_NUM_THREADS=$LEAN_NUM_THREADS); the build output follows when the build ends"
BUILD_LOG="$(lake build 2>&1)" || { echo "$BUILD_LOG"; fail "lake build failed"; }
# the only tolerated warnings are the `sorry` warnings of Challenge.lean, exactly one per compared theorem
echo "$BUILD_LOG" | grep -vE "$SORRY_RE" || true
n_expected="$("$PY" -B -c 'import json; print(len(json.load(open("comparator.json"))["theorem_names"]))')"
n_sorry="$(echo "$BUILD_LOG" | grep -cE "$SORRY_RE" || true)"
UNEXPECTED="$(echo "$BUILD_LOG" | grep -E "(^|[^A-Za-z])(error|warning):" | grep -vE "$SORRY_RE" || true)"
if [ -n "$UNEXPECTED" ]; then
  echo "$UNEXPECTED"; fail "lake build reported errors or warnings other than the Challenge.lean statement holes"
fi
[ "$n_sorry" -eq "$n_expected" ] || fail "expected $n_expected sorry warnings from Challenge.lean in the build log, found $n_sorry"
echo "PASS: lake build with $n_expected statement holes in Challenge.lean and no other warning"

echo "== 3. Challenge.lean: exactly the compared statements are holes"
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
n_expected="$("$PY" -B -c 'import json; print(len(json.load(open("comparator.json"))["theorem_names"]))')"
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || { cat "$tmpdir/challenge.log"; fail "Challenge.lean did not elaborate"; }
cat "$tmpdir/challenge.log"
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq "$n_expected" ] || fail "expected $n_expected sorry warnings in Challenge.lean, found $n_sorry"
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  cat "$tmpdir/challenge.log"; fail "unexpected diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborates with exactly the $n_expected statement holes"

echo "== 4. Lean gate: build, leanchecker kernel replay, axiom audit of the compared theorems"
gate_args="--root $PWD --module Erdos195.MainTheorem --module Solution"
for name in $("$PY" -B -c 'import json; print(" ".join(json.load(open("comparator.json"))["theorem_names"]))'); do
  gate_args="$gate_args --theorem $name"
done
"$PY" -B scripts/lean_gate.py $gate_args | tee "$tmpdir/gate.log"
grep -qx "RESULT: PASS" "$tmpdir/gate.log" || fail "Lean gate did not print RESULT: PASS"

echo "== 5. Comparator on Challenge and Solution"
lake comparator --config comparator.json | tee "$tmpdir/comparator.log"
grep -q "Your solution is okay" "$tmpdir/comparator.log" || fail "comparator did not accept the solution"

echo "== 6. Exact-arithmetic replay of attempt_14_cert.json (paper Theorem 3, 3.7537326836; not in Lean)"
CERT_OUT="$("$PY" -B -O scripts/verify_195_bank.py --cert data/attempt_14_cert.json)" \
  || { echo "$CERT_OUT"; fail "data/attempt_14_cert.json rejected by verify_195_bank.py"; }
BANK_EXACT="$("$PY" - "$CERT_OUT" <<'PYEOF'
import json, sys
text = sys.argv[1]
if not text.rstrip().endswith("ALL_CHECKS_PASSED"):
    sys.exit("certificate replay did not finish with ALL_CHECKS_PASSED")
res = json.loads(text[: text.rindex("ALL_CHECKS_PASSED")])
if res["trunc_10"] != "3.7537326836":
    sys.exit(f"unexpected value {res['trunc_10']}")
expected = {"Rect", "Cell", "AP4", "AP", "Fork6", "Tri", "Glue", "Fork", "TriLow", "F3a", "Back", "Bridge"}
if set(res["counts"]) - expected:
    sys.exit(f"unexpected row families {sorted(set(res['counts']) - expected)}")
print(f"attempt_14_cert.json (verify_195_bank.py): {res['constraints']} rows, families {sorted(res['counts'])}", file=sys.stderr)
print(f"exact value {res['exact_bound']}", file=sys.stderr)
print(f"downward truncation {res['trunc_10']}", file=sys.stderr)
print(res["exact_bound"])
PYEOF
)"

echo "== 6b. Independent LCM-scaled exact integer verifier (self-test + attempt_14_cert.json)"
LCM_SELF="$("$PY" -B -O scripts/verify_195_lcm_exact.py --self-test)" || { echo "$LCM_SELF"; fail "verify_195_lcm_exact.py --self-test failed"; }
echo "$LCM_SELF"
[ "$(echo "$LCM_SELF" | tail -1)" = "CONTROL_OK" ] || { echo "$LCM_SELF"; fail "verify_195_lcm_exact.py --self-test failed"; }
LCM_OUT="$("$PY" -B -O scripts/verify_195_lcm_exact.py --cert data/attempt_14_cert.json)" \
  || { echo "$LCM_OUT"; fail "scripts/verify_195_lcm_exact.py rejected data/attempt_14_cert.json"; }
"$PY" - "$LCM_OUT" "$BANK_EXACT" <<'PYEOF'
import sys
text, bank_exact = sys.argv[1], sys.argv[2].strip()
lines = [l.strip() for l in text.splitlines() if l.strip()]
if not lines or lines[-1] != "ALL_CHECKS_PASSED":
    sys.exit("verify_195_lcm_exact.py did not finish with ALL_CHECKS_PASSED")
kv = {}
for line in lines[:-1]:
    if ": " in line:
        k, v = line.split(": ", 1)
        kv[k.strip()] = v.strip()
if kv.get("trunc_10") != "3.7537326836":
    sys.exit(f"unexpected trunc_10: {kv.get('trunc_10')}")
if kv.get("overlap_rows") != "0":
    sys.exit(f"unexpected overlap_rows: {kv.get('overlap_rows')}")
if kv.get("exact_bound") != bank_exact:
    sys.exit("dual-verifier exact_bound mismatch between verify_195_bank.py and verify_195_lcm_exact.py")
print("verify_195_lcm_exact.py OK: exact_bound matches verify_195_bank.py, overlap_rows=0, trunc_10=3.7537326836")
PYEOF

if [ "$QUICK" = 1 ]; then
  echo "== 7. Verifier self-test skipped (--quick) =="
else
  echo "== 7. Verifier self-test: 3.7386, 3.7183, 3.7129 certificates, Lean certificate, controls (about 70 s)"
  BANK_SELF="$("$PY" -B scripts/verify_195_bank.py --self-test)" || { echo "$BANK_SELF"; fail "verify_195_bank.py --self-test failed"; }
  echo "$BANK_SELF"
  [ "$(echo "$BANK_SELF" | tail -1)" = "ALL_CHECKS_PASSED" ] || { echo "$BANK_SELF"; fail "verify_195_bank.py --self-test failed"; }
fi

echo "== 8. Data checksums and paper"
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c data/SHA256SUMS
elif command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c data/SHA256SUMS
else
  echo "no shasum or sha256sum found: checksum step skipped"
fi
[ -s paper/erdos195_rank_growth.tex ] && [ -s paper/erdos195_rank_growth.pdf ] \
  || fail "paper/erdos195_rank_growth.tex or .pdf missing"
echo "paper OK"

trap - ERR
echo "VERIFY_OK"
