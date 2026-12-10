"""Build the project and check the published results and their paper transcription."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def fetch_cache():
    files = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"]).decode().split("\0")
    imports = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(Mathlib(?:\.[\w]+)+)", re.M)
    modules = {m for f in files if f for m in imports.findall(Path(f).read_text(encoding="utf-8"))}
    if not modules:
        raise SystemExit("No Mathlib imports found")
    subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], check=True)


def audit_file(path):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
        stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    expected = set(re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.M))
    reports = {}
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if match is None or match[1] in reports:
            raise SystemExit(f"{path}: unexpected or duplicate report: {line}")
        reports[match[1]] = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
    if not expected or reports.keys() != expected:
        raise SystemExit(f"{path}: missing or unexpected axiom reports: {expected ^ reports.keys()}")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true",
                        help="fetch the Mathlib cache for the project's imports before building")
    parser.add_argument("--check-metadata", action="store_true",
                        help="compare formalization.yaml with the audit (requires ruamel.yaml)")
    args = parser.parse_args()
    os.chdir(Path(__file__).resolve().parents[1])
    subprocess.run(["lake", "env", "lean", "--version"], check=True)
    subprocess.run([sys.executable, "verification/check-layout.py"], check=True)
    if args.fetch_cache:
        fetch_cache()
    subprocess.run(["lake", "--wfail", "build", "IrregularRegular", "Solution"], check=True)
    subprocess.run(["lake", "build", "Challenge"], check=True)

    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    libdir = subprocess.check_output(["lake", "env", "lean", "--print-libdir"], encoding="utf-8").strip()
    package_dirs = [str(Path(manifest["packagesDir"]) / p["name"]) for p in manifest["packages"]]
    subprocess.run(["lake", "env", "lean", "--run", "verification/ImportAudit.lean",
                    libdir, *package_dirs], check=True)

    reports = audit_file(Path("verification/StatementProbe.lean"))
    reports.update(audit_file(Path("verification/Audit.lean")))
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    required = {*config["theorem_names"], "PaperStatement.theorem_2_1"}
    if required - reports.keys():
        raise SystemExit(f"Missing axiom reports for {required - reports.keys()}")
    permitted = set(config["permitted_axioms"])
    for name, used in reports.items():
        if used - permitted:
            raise SystemExit(f"{name} uses disallowed axioms: {used - permitted}")
    print(f"Axiom allowlist passed for {len(reports)} declarations.")

    if args.check_metadata:
        from ruamel.yaml import YAML

        metadata = YAML(typ="safe").load(Path("formalization.yaml"))
        if metadata["version"] != "v0.4":
            raise SystemExit("Expected formalization.yaml schema version v0.4")
        declared = set(metadata["status"]["axioms"])
        used = set().union(*reports.values())
        if declared != used:
            raise SystemExit(f"Metadata lists {sorted(declared)}; Lean reports {sorted(used)}")
        print(f"Metadata matches the audited axioms: {', '.join(sorted(used))}.")


if __name__ == "__main__":
    main()
