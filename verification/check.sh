#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean --version
python3 verification/check-layout.py
lake build IrregularRegular Challenge Solution
packages="$(python3 -c 'import json; print("\n".join(p["name"] for p in json.load(open("lake-manifest.json"))["packages"]))')"
allowed=("$(lean --print-libdir)")
while IFS= read -r package; do
  allowed+=(".lake/packages/$package")
done <<< "$packages"
lake env lean --run verification/ImportAudit.lean "${allowed[@]}"
lake env lean verification/StatementProbe.lean
audit="$(lake env lean verification/Audit.lean)"
printf '%s\n' "$audit"
AUDIT_OUTPUT="$audit" python3 -c '
import os, re
from pathlib import Path
expected = set(re.findall(r"^#print axioms (\S+)$", Path("verification/Audit.lean").read_text(), re.M))
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for line in os.environ["AUDIT_OUTPUT"].splitlines():
    m = re.fullmatch(r"\x27([^\x27]+)\x27 depends on axioms: \[(.*)\]", line)
    if m is None or m[1] in seen:
        raise SystemExit(f"Unexpected or duplicate axiom report: {line}")
    seen.add(m[1])
    used = {a.strip() for a in m[2].split(",") if a.strip()}
    if not used <= allowed:
        raise SystemExit(f"{m[1]} uses disallowed axioms: {used - allowed}")
if not expected or seen != expected:
    raise SystemExit(f"Axiom report is incomplete: {expected - seen}")
print(f"Axiom allowlist passed for {len(seen)} declarations.")
'
