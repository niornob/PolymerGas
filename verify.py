"""Verify the pinned PolymerGas snapshot. Run with python3 -I -S -X utf8 verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PYTHON = [sys.executable, "-I", "-S", "-X", "utf8"]
LEAN = ["lake", "env", "lean", "-DwarningAsError=true"]
CHECK = PYTHON + ["tools/check.py"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(command, capture=False):
    print("+", *command, flush=True)
    if not capture:
        subprocess.run(command, check=True)
        return
    p = subprocess.run(command, capture_output=True, encoding="utf8", errors="strict")
    if p.returncode or p.stderr or re.search(r"(?im)^(?:PANIC|.*(?:warning|error):)", p.stdout):
        sys.stderr.write(p.stdout[-2500:] + p.stderr[-2500:])
        raise SystemExit("Unexpected diagnostic or failure in " + " ".join(command))
    return p.stdout


def verify_inventory():
    rows = Path("SHA256SUMS").read_text(encoding="utf8").splitlines()
    known = set()
    for line in rows:
        digest, path = line.split("  ", 1)
        require(path not in known and Path(path).is_file(), f"Duplicate or missing file {path}")
        require(hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest,
                f"Unexpected file contents in {path}")
        known.add(path)
    for d in ("PolymerGas", "tools", "audit"):
        for path in Path(d).rglob("*.lean"):
            require(path.as_posix() in known, f"Unlisted Lean file {path}")
    require(not Path("lakefile.lean").exists(), "Unexpected Lake override")
    print(f"Verified {len(known)} SHA-256 entries. This checks integrity relative to this snapshot.")


def check_packages():
    packages = json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))["packages"]
    require(len(packages) == 9, "Unexpected dependency count")
    for pkg in packages:
        folder = Path(".lake/packages", pkg["name"])
        git = ["git", "-C", str(folder)]
        require(run(git + ["rev-parse", "HEAD"], True).strip() == pkg["rev"],
                f"Revision mismatch for {folder}")
        require(not run(git + ["status", "--porcelain", "--untracked-files=no"], True).strip(),
                f"Tracked dependency edits in {folder}")
    print("All nine checkouts match the manifest and have clean tracked files.")


def check_statements(output):
    expected = Path("docs/statements.txt").read_text(encoding="utf8")
    require(output == expected, "Printed types, axioms or selected definitions changed.")
    rows = json.loads(Path("results.json").read_text(encoding="utf8"))["results"]
    require(len(rows) == len({r["name"] for r in rows}) == 18, "Unexpected result count")
    for row in rows:
        name = row["name"]
        report = "'" + name + "' depends on axioms: [" + ", ".join(row["axioms"]) + "]"
        require(row["lean_type"].startswith(name + " ") and
                row["lean_type"] + "\n" + report + "\n" in output, "Record mismatch for " + name)
    print("All 18 types and axiom reports match the catalogue. Selected definitions match.")


def check_index(folder):
    expected = {}
    for line in Path("theorems.jsonl").read_text(encoding="utf8").splitlines():
        item = json.loads(line)
        name = item["name"]
        source = Path(item["source"]).read_text(encoding="utf8").splitlines()[item["line"] - 1]
        require(name not in expected and name.split(".")[-1] in source, "Source mismatch for " + name)
        expected[name] = item
    require(len(expected) == 3146, "Wrong size of public index")
    actual = {}
    for path in sorted(Path("audit").glob("*.lean")):
        log = (Path(folder) / (path.stem + ".log")).read_text(encoding="utf-8-sig")
        for name, ax in re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|"
                                   r"does not depend on any axioms)$", log, re.M):
            if name in expected:
                require((re.split(r",\s*", ax) if ax else []) == expected[name]["axioms"],
                        "Axiom mismatch for " + name)
                actual.setdefault(name, set()).add(path.as_posix())
    for name, item in expected.items():
        require(sorted(actual.get(name, ())) == item["audits"], "Audit list mismatch for " + name)
    print("Matched the full public theorem index and its axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also run all 58 individual audit files")
    parser.add_argument("--require-paper", action="store_true", help="fail if ../revision is absent")
    parser.add_argument("--inventory-only", action="store_true", help="offline file and index checks only")
    args = parser.parse_args()
    require(not (args.inventory_only and args.full), "Select one verification mode")
    os.chdir(ROOT)
    verify_inventory()
    if args.require_paper:
        require((ROOT.parent / "revision").is_dir(), "Expected the TeX files under ../revision")
    run(CHECK)
    if args.inventory_only:
        check_statements(Path("docs/statements.txt").read_text(encoding="utf8"))
        print("Offline inventory only. Lean was not run.")
        return
    # Full audits have extra Mathlib imports outside the proof library.
    # Explicit Lake module targets also work without a downloaded cache.
    targets = ["PolymerGas"]
    if args.full:
        targets += ["+Mathlib.Analysis.Complex.ExponentialBounds", "+Mathlib.Algebra.Field.ZMod"]
    run(["lake", "--wfail", "--no-cache", "build", *targets])
    verify_inventory()
    check_packages()
    library = run(LEAN + ["tools/AuditLibrary.lean"], True)
    require("Checked 8944 constant entries in 979 modules" in library, "Library audit incomplete")
    print(library.strip())
    check_statements(run(LEAN + ["tools/Statements.lean"], True))
    run(LEAN + ["tools/Examples.lean"], True)
    replay = run(LEAN + ["--run", "tools/Replay.lean"], True)
    require("Replayed 8940 entries in 979 modules" in replay, "Kernel replay incomplete")
    print(replay.strip())
    if args.full:
        with tempfile.TemporaryDirectory(prefix="polymergas-") as temp:
            files = sorted(Path("audit").glob("*.lean"))
            require(len(files) == 58, "Unexpected number of audit files")
            for path in files:
                log = run(LEAN + [path.as_posix()], True)
                (Path(temp) / (path.stem + ".log")).write_text(log, encoding="utf8")
            run(CHECK + ["--audit-logs", temp])
            check_index(temp)
    else:
        scope = run(LEAN + ["audit/Scope.lean"], True)
        require("'PolymerGas.Review.verified_fixed_limits' depends on axioms" in scope,
                "Missing fixed-probability result")
    print("Passed the", "full" if args.full else "standard", "same-kernel checks.")


if __name__ == "__main__":
    main()
