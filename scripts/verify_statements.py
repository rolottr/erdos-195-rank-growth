#!/usr/bin/env python3
"""Textual checks on Challenge.lean, Solution.lean and the proof modules (no Lean needed).

1. The seven definitions of Challenge.lean (`List.IsAPOfLengthWith`, `List.IsAPOfLength`,
   `HasMonotoneAP`, `Erdos195Set`, `HasMonotoneAP_direct`, `T_Z`, `erdos_195_rank_growth_ge_stmt`)
   are identical, word for word, to the declarations of `Erdos195/Definitions.lean` and
   `Erdos195/Bounds.lean`.
2. Challenge.lean and Solution.lean are exactly what scripts/gen_statements.py writes.
3. Every theorem of comparator.json is stated once in Challenge.lean (with `sorry`) and once in
   Solution.lean (without), with identical statements; no other theorem is stated in either file.
4. Each statement is the statement of the `*_thm` theorem of the proof module that proves it.
5. The two upstream variants `Erdos195.erdos_195.variants.leq_4_bound` and `leq_5_bound` (upper
   bounds on an `sSup` without `BddAbove`) and their mirrors `erdos_195_leq_4_bound_stmt` /
   `erdos_195_leq_5_bound_stmt` are not compared.
6. Neither Solution.lean nor any module it imports contains `sorry`, `admit`, `native_decide`,
   `ofReduceBool`, `trustCompiler` or `debug.skipKernelTC`; Challenge.lean contains `sorry` only
   as the proof of a compared theorem.
7. The copies of the upstream definitions are the upstream text: `upstream/` stores the two
   upstream files word for word (their SHA-256 are fixed below), and the bodies of
   `List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP` and `Erdos195Set` in
   `Erdos195/Definitions.lean` are those files' text, with the binders that upstream takes from
   its `variable` line written out.
"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_statements  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
BANNED = ["sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler", "debug.skipKernelTC", "axiom"]
UPSTREAM_VARIANTS = ["erdos_195_leq_4_bound_stmt", "erdos_195_leq_5_bound_stmt"]
UPSTREAM_COMMIT = gen_statements.UPSTREAM_COMMIT
UPSTREAM_FILES = {
    "FormalConjectures/ErdosProblems/195.lean": (
        "formal-conjectures-" + UPSTREAM_COMMIT[:8] + "-FormalConjectures-ErdosProblems-195.lean.txt",
        "6be8229ead53b508eaea95e381d542e81368c0cc05d0718ded2cd439c9ab8bb1"),
    "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean": (
        "formal-conjectures-" + UPSTREAM_COMMIT[:8] + "-FormalConjecturesForMathlib-Combinatorics-AP-Basic.lean.txt",
        "0b4811b451b8d630e2a999f78fc1581c0f9d4609772d78ca2f864e18ae860fde"),
}
# (upstream file, definition, the upstream `variable` binders written out in front of its own)
UPSTREAM_DEFS = [
    ("FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean", "List.IsAPOfLengthWith", "{α : Type*} [AddCommMonoid α] "),
    ("FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean", "List.IsAPOfLength", "{α : Type*} [AddCommMonoid α] "),
    ("FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean", "HasMonotoneAP", "{α : Type*} [AddCommMonoid α] "),
]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_comments(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)  # line comments
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)  # docstrings
    return re.sub(r"/-(?!/).*?-/", "", text, flags=re.S)  # block comments


def decl(text, name):
    m = re.search(r"(?m)^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"(?![\w.])", text)
    if not m:
        sys.exit(f"FAIL: definition {name} not found")
    rest = text[m.end():]
    e = re.search(r"(?m)^(?:@\[|end\b|namespace\b|(?:noncomputable\s+)?(?:def|theorem)\b)", rest)
    return norm(text[m.start():m.end() + (e.start() if e else len(rest))])


def theorem_stmt(text, name):
    """The statement of `theorem name`, between the name and the `:=` of its proof."""
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"(?![\w])(.*?):=", text, re.S)
    if not m:
        sys.exit(f"FAIL: theorem {name} not found")
    return norm(m.group(1))


def main():
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = [n.split(".", 1)[1] for n in comparator["theorem_names"]]

    # 1. the definitions, word for word (comments stripped, so a following docstring does not count)
    ch_code = strip_comments(challenge)
    for path, name in gen_statements.DEFINITIONS:
        source = strip_comments((ROOT / path).read_text(encoding="utf-8"))
        if decl(source, name) != decl(ch_code, name):
            sys.exit(f"FAIL: Challenge.lean: definition {name} differs from {path}")
    print(f"PASS: the {len(gen_statements.DEFINITIONS)} definitions of Challenge.lean are word for word those of the proof modules")

    # 2. the generator reproduces both files
    if subprocess.run([sys.executable, str(ROOT / "scripts/gen_statements.py"), "--check"], capture_output=True, text=True).returncode:
        sys.exit("FAIL: Challenge.lean or Solution.lean differs from scripts/gen_statements.py")
    print("PASS: Challenge.lean and Solution.lean are what scripts/gen_statements.py writes")

    # 3. the statements
    ch = {m.group(1): norm(m.group(2)) for m in re.finditer(r"(?m)^theorem (\w+) ?(.*?) := by\n  sorry$", challenge, re.S)}
    so = {m.group(1): norm(m.group(2)) for m in re.finditer(r"(?m)^theorem (\w+) ?(.*?) :=", solution, re.S)}
    if sorted(ch) != sorted(names):
        sys.exit(f"FAIL: Challenge.lean states {sorted(ch)}, comparator.json names {sorted(names)}")
    if sorted(so) != sorted(names):
        sys.exit(f"FAIL: Solution.lean proves {sorted(so)}, comparator.json names {sorted(names)}")
    for name in names:
        if ch[name] != so[name]:
            sys.exit(f"FAIL: statement {name} differs between Challenge.lean and Solution.lean")
    print(f"PASS: the {len(names)} statements are identical in Challenge.lean and Solution.lean and are those of comparator.json")

    # 4. each statement is the statement of the proof module's `*_thm` theorem
    for name, path, _doc in gen_statements.HEADLINES:
        proved = theorem_stmt((ROOT / path).read_text(encoding="utf-8"), name + "_thm")
        if proved != ch[name]:
            sys.exit(f"FAIL: statement {name} differs from theorem {name}_thm of {path}")
    if sorted(h[0] for h in gen_statements.HEADLINES) != sorted(names):
        sys.exit("FAIL: gen_statements.HEADLINES and comparator.json name different theorems")
    print(f"PASS: each of the {len(names)} statements is the statement of the `*_thm` theorem of its proof module")

    # 5. the upstream sSup variants are not compared
    compared = set(names)
    for v in UPSTREAM_VARIANTS:
        if any(v in n for n in compared):
            sys.exit(f"FAIL: an upstream sSup variant ({v}) is among the compared theorems")
    if "bounds_stub" in compared:
        sys.exit("FAIL: bounds_stub is among the compared theorems")
    print("PASS: the upstream sSup variants leq_4_bound / leq_5_bound and bounds_stub are not compared")

    # 6. banned constructs
    challenge_proofs = strip_comments(challenge)
    n_sorry = len(re.findall(r"\bsorry\b", challenge_proofs))
    if n_sorry != len(names):
        sys.exit(f"FAIL: Challenge.lean has {n_sorry} sorry, expected {len(names)}")
    modules = sorted((ROOT / "Erdos195").glob("*.lean"))
    for text, label in [(solution, "Solution.lean")] + [(m.read_text(encoding="utf-8"), m.name) for m in modules]:
        code = strip_comments(text)
        for word in BANNED[:-1]:
            if re.search(r"\b" + re.escape(word) + r"\b", code):
                sys.exit(f"FAIL: {label} contains {word}")
        if re.search(r"(?m)^\s*(?:private\s+)?axiom\b", code):
            sys.exit(f"FAIL: {label} declares an axiom")
        if not text.startswith("module\n"):
            sys.exit(f"FAIL: {label} has no module header")
    for text, label in [(challenge, "Challenge.lean"), ((ROOT / "Erdos195.lean").read_text(encoding="utf-8"), "Erdos195.lean")]:
        # a plain license comment may precede `module`; a docstring may not
        if not re.match(r"(?s)^(?:/-\n.*?-/\s*)*module\n", text):
            sys.exit(f"FAIL: {label} has no module header")
    print(f"PASS: no sorry, admit, native_decide, ofReduceBool, trustCompiler, debug.skipKernelTC or axiom in Solution.lean or the {len(modules)} modules; every file has a module header")

    # 7. the upstream copies, against the stored upstream files
    upstream = {}
    for path, (stored, sha) in UPSTREAM_FILES.items():
        data = (ROOT / "upstream" / stored).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            sys.exit(f"FAIL: upstream/{stored} is not the stored copy of {path} at {UPSTREAM_COMMIT}")
        upstream[path] = strip_comments(data.decode("utf-8"))
    ours = strip_comments((ROOT / "Erdos195/Definitions.lean").read_text(encoding="utf-8"))
    for path, name, binders in UPSTREAM_DEFS:
        expected = "def " + name + " " + binders + decl(upstream[path], name)[len("def " + name):].lstrip()
        if decl(ours, name) != expected:
            sys.exit(f"FAIL: definition {name} of Erdos195/Definitions.lean is not the text of {path} at {UPSTREAM_COMMIT}")
    p195 = UPSTREAM_FILES["FormalConjectures/ErdosProblems/195.lean"][0]
    code = strip_comments((ROOT / "upstream" / p195).read_text(encoding="utf-8"))
    body = decl(ours, "Erdos195Set")
    body = body[body.index(":=") + 2:].strip()
    if body != "{k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}" or code.count("sSup " + body) != 3:
        sys.exit("FAIL: Erdos195Set is not the set of FormalConjectures/ErdosProblems/195.lean")
    print(f"PASS: List.IsAPOfLengthWith, List.IsAPOfLength, HasMonotoneAP and Erdos195Set are the text of the two upstream files "
          f"of google-deepmind/formal-conjectures at {UPSTREAM_COMMIT[:12]} stored under upstream/")
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
