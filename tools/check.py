"""Offline checks for source drift, target links and optional Lean audit logs."""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--audit-logs", type=Path, metavar="DIR",
                    help="check UTF-8 logs named after the audit files, e.g. StageA.log")
parser.add_argument("--compare-library", type=Path, metavar="CHECKOUT",
                    help="compare library sources and build inputs against another checkout")
args = parser.parse_args()


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def library_files(root):
    return {path.relative_to(root) for path in (root / "PolymerGas").rglob("*.lean")}


def public_index():
    """Check the project's one-import-per-line and named namespace conventions."""
    modules = {"PolymerGas", *(".".join(p.with_suffix("").parts) for p in library_files(ROOT))}
    todo = ["PolymerGas"]
    seen, theorems = set(), set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        require(module in modules, f"Unknown local import {module}")
        seen.add(module)
        path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        names = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if match := re.fullmatch(r"import (PolymerGas(?:\.\w+)+)\s*", line):
                todo.append(match[1])
            if match := re.match(r"^namespace ([\w.]+)", line):
                names.append(match[1])
            if match := re.match(r"^end ([\w.]+)", line):
                if names and names[-1] == match[1]:
                    names.pop()
            match = re.match(r"^(?:@\[[^]]+\] )?(?:protected )?(?:theorem|lemma) ([\w.']+)", line)
            if match:
                full = ".".join([*names, match[1]])
                require(full not in theorems, f"Duplicate theorem in source index: {full}")
                theorems.add(full)
    require(seen == modules, f"Outside public import: {sorted(modules - seen)}")
    print(f"Public import reaches {len(seen)-1} library modules.")
    return theorems


theorems = public_index()
if args.compare_library:
    other = args.compare_library
    files = library_files(ROOT)
    require(files == library_files(other), "Library module lists differ.")
    files.update(map(Path, ["PolymerGas.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]))
    for path in sorted(files):
        require((ROOT / path).read_text(encoding="utf-8") == (other / path).read_text(encoding="utf-8"),
                f"Replay input differs: {path}")
    print(f"Matched {len(files)} library and build inputs after newline normalization.")


plan = (ROOT / "PLAN.md").read_text(encoding="utf-8")
targets = re.findall(
    r"^\| ([B2-6]\.\d)(?:, supporting)? \| (\S+) \| \[`([\w.]+)`\]\((PolymerGas/[\w/]+\.lean)\)"
    r" \| \[Audit\]\((audit/\w+\.lean)\) \|", plan, re.M)
require(len(targets) == 17 and all(len({row[i] for row in targets}) == 17 for i in range(3)),
        "Expected 17 distinct target numbers, anchors and declarations.")
citation = ("6.1", "thm:DS-middle-torus", "Gauge.duncan_schweinhart",
            "PolymerGas/Gauge/DuncanSchweinhart.lean", "audit/SectionSix.lean")
require(all(token in plan for token in citation[1:]), "Missing 6.1 register link.")
originals = [
    ("6.2 implication", "thm:spatial-twist", "Gauge.spatial_transition",
     "PolymerGas/Gauge/Transition.lean", "audit/Transition.lean"),
    ("6.3 implication", "prop:toric-gauge-consequences", "Gauge.toric_gauge_consequences",
     "PolymerGas/Gauge/Toric.lean", "audit/Wilson.lean"),
]
for number, anchor, name, _, _ in originals:
    require((number[:3], anchor, name + "_of_odd_prime", "PolymerGas/Gauge/SectionSix.lean",
             "audit/SectionSix.lean") in targets, "Missing strengthened " + number[:3])
checked = targets + [citation] + originals
for number, anchor, name, module, audit in checked:
    require("PolymerGas." + name in theorems, f"Unknown target declaration {name}")
    source_text = (ROOT / module).read_text(encoding="utf-8")
    checks = (ROOT / audit).read_text(encoding="utf-8").splitlines()
    parts = name.split(".")
    suffixes = [".".join(parts[i:]) for i in range(len(parts))]
    require(any(re.search(r"^theorem " + re.escape(n) + r"\b", source_text, re.M)
                for n in suffixes), f"{number}: missing theorem {name} in {module}")
    require(any(all(f"{cmd} {n}" in checks for cmd in ("#check", "#print", "#print axioms"))
                for n in ["PolymerGas." + name, *suffixes]),
            f"{number}: missing declaration audit for {name} in {audit}")
print("Matched 17 targets, Theorem 6.1, both original implications and their audit commands.")

baseline = (ROOT / "docs/sources.sha256").read_text(encoding="utf-8").splitlines()
source = ROOT.parent / "revision"
if source.is_dir():
    current = [f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}"
               for p in sorted(source.glob("*.tex"))]
    require(sorted(baseline) == sorted(current), "Manuscript changed. Review affected targets.")
    print("Matched", len(current), "TeX sources.")
    anchors = [row[1] for row in targets]
    tex = "\n".join((source / f).read_text(encoding="utf-8")
                    for f in ("draft-sections.tex", "low-activity-section.tex"))
    for anchor in anchors + [citation[1]]:
        require(tex.count(r"\label{" + anchor + "}") == 1, "Missing or ambiguous anchor " + anchor)
    print("Matched 17 target anchors and the cited Theorem 6.1.")
else:
    print("Standalone checkout. Manuscript comparison unavailable.")

if args.audit_logs:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    reports = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|"
                         r"does not depend on any axioms)$", re.M)
    reported = set()
    total = 0
    audits = sorted((ROOT / "audit").glob("*.lean"))
    for path in audits:
        log = (args.audit_logs / (path.stem + ".log")).read_text(encoding="utf-8-sig")
        require(not re.search(r"warning:|error[:(]|sorryAx|^axiom ", log, re.M),
                f"Unexpected diagnostic in {path.stem}.log")
        commands = re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.M)
        entries = reports.findall(log)
        require(len(entries) == len(commands) > 0, f"Incomplete axiom reports for {path.name}")
        for short, (full, axioms) in zip(commands, entries):
            reported.add(full)
            require(full == short or full.endswith("." + short),
                    f"{path.name}: expected {short}, got {full}")
            # Lean wraps the list across lines for long declaration names.
            require(not axioms or set(re.split(r",\s+", axioms)) <= allowed,
                    f"{full}: unexpected axiom list {axioms}")
        for number, _, name, _, audit in checked:
            if path == ROOT / audit:
                require(any(full == "PolymerGas." + name for full, _ in entries),
                        f"{number}: no axiom report for PolymerGas.{name}")
        total += len(entries)
    missing = sorted(theorems - reported)
    require(not missing, f"Missing {len(missing)} theorem reports. First ten: {missing[:10]}")
    print(f"Matched {total} axiom reports in {len(audits)} logs, including all 17 targets and 6.1.")
    print(f"Covered all {len(theorems)} public theorem names in the source index.")
