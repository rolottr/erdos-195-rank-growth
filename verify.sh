#!/usr/bin/env bash
# End-to-end verification for this repository.
# Runs from a clean clone: source scan, Lean build, axiom audit, exact-arithmetic
# replay of the certificates. Ends with the single line VERIFY_OK, or exits
# non-zero with VERIFY_FAILED.
#
# Usage: ./verify.sh          full run (Lean, axioms, 3.7537 certificate, self-test)
#        ./verify.sh --quick  skip the verifier self-test (saves about 70 s)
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

LEAN_FILES="Erdos195.lean Erdos195/*.lean Audit.lean"

echo "== 1. Source scan =="
"$PY" - $LEAN_FILES <<'PYEOF'
import re, sys
bad = []
patterns = {
    "sorry": r"\bsorry\b",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "axiom declaration": r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)?axiom\s",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[\s*extern\b",
    "debug.skipKernelTC": r"skipKernelTC",
}
for path in sys.argv[1:]:
    text = open(path, encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)   # block and doc comments
    code = re.sub(r"--[^\n]*", "", code)              # line comments
    for name, pat in patterns.items():
        for m in re.finditer(pat, code, re.M):
            bad.append(f"{path}: {name}")
if bad:
    print("\n".join(sorted(set(bad))))
    sys.exit(1)
print(f"source scan OK ({len(sys.argv) - 1} files; no sorry, admit, native_decide, unsafe, axiom)")
PYEOF

echo "== 2. lake build =="
if [ ! -d .lake/packages/mathlib ]; then
  echo "Mathlib not present: fetching the prebuilt Mathlib cache (lake exe cache get)"
  lake exe cache get
fi
BUILD_LOG="$(mktemp)"
lake build 2>&1 | tee "$BUILD_LOG"
if grep -Eq "(^|[^A-Za-z])(error|warning):" "$BUILD_LOG"; then
  rm -f "$BUILD_LOG"; fail "lake build reported errors or warnings"
fi
rm -f "$BUILD_LOG"

echo "== 3. Axiom audit (lake env lean Audit.lean) =="
AUDIT_LOG="$(mktemp)"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  Audit.lean > "$AUDIT_LOG" 2>&1 || { cat "$AUDIT_LOG"; rm -f "$AUDIT_LOG"; fail "Audit.lean failed"; }
"$PY" - "$AUDIT_LOG" <<'PYEOF'
import re, sys
out = open(sys.argv[1], encoding="utf-8").read()
if re.search(r":\d+:\d+: (error|warning)", out):
    sys.exit("audit: errors or warnings in Audit.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
for name, ax in rows:
    extra = {a.strip() for a in ax.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"audit: {name} uses {sorted(extra)}")
required = [
    "Erdos195.MultiScale.uncond_multiscale_rank_growth",
    "Erdos195.erdos_195_rank_growth_ge_36563_10000",
    "Erdos195.erdos_195_ereal_limsup_ge_36563_10000",
    "Erdos195.erdos_195_rank_growth_ge_three",
    "Erdos195.erdos_195_rank_growth_ge_6903_2000",
    "Erdos195.erdos_195_ereal_limsup_ge_6903_2000",
    "Erdos195.erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond",
    "Erdos195.erdos_195_rank_growth_ge_baseline_uncond",
    "Erdos195.erdos_195_rank_growth_ge_certZ_uncond",
]
found = dict(rows)
missing = [n for n in required if n not in found]
if missing:
    sys.exit(f"audit: missing headline declarations {missing}")
for n in required:
    print(f"  {n}: [{found[n]}]")
print(f"audit OK ({len(rows)} declarations, axioms within {sorted(allowed)})")
PYEOF
rm -f "$AUDIT_LOG"

echo "== 4. Exact-arithmetic replay of the improved certificate attempt_14_cert.json (about 50 s) =="
CERT_OUT="$("$PY" -B scripts/verify_195_bank.py --cert data/attempt_14_cert.json)" \
  || { echo "$CERT_OUT"; fail "data/attempt_14_cert.json rejected"; }
"$PY" - "$CERT_OUT" <<'PYEOF'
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
print(f"attempt_14_cert.json: {res['constraints']} rows, families {sorted(res['counts'])}")
print(f"exact value {res['exact_bound']}")
print(f"downward truncation {res['trunc_10']}")
PYEOF

if [ "$QUICK" = 1 ]; then
  echo "== 5. Verifier self-test skipped (--quick) =="
else
  echo "== 5. Verifier self-test: 3.7386, 3.7183, 3.7129 certificates, Lean certificate, controls (about 70 s) =="
  "$PY" -B scripts/verify_195_bank.py --self-test | tee /dev/stderr | tail -1 | grep -qx "ALL_CHECKS_PASSED" \
    || fail "verify_195_bank.py --self-test failed"
fi

echo "== 6. Data checksums and paper =="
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
