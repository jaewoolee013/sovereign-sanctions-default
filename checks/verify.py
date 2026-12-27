"""Recheck the audit, result index and exact examples from this release.

Run after 'lake build QR02'. Optional --replay checks all 105 modules again.
No third-party Python packages are required.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CHECKS = Path(__file__).resolve().parent
ROOT = CHECKS.parent
ENV = dict(os.environ)
ENV.pop("LEAN_PATH", None)
ENV.setdefault("LEAN_NUM_THREADS", "2")
ENV["PYTHONDONTWRITEBYTECODE"] = "1"
ENV.pop("PYTHONOPTIMIZE", None)


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def run(*command):
    result = subprocess.run(command, cwd=ROOT, env=ENV, text=True,
                            encoding="utf-8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout.splitlines()


def examples():
    for script in ("check_words", "check_cells", "independent", "compare", "retention"):
        run(sys.executable, "-B", str(CHECKS / (script + ".py")))
        print("PASS", script)


def project():
    sources = sorted(p.stem for p in ROOT.glob("*.lean"))
    lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    globs = re.search(r"^globs = (.+)$", lakefile, re.MULTILINE)
    require(globs and json.loads(globs[1]) == sources and len(sources) == 105,
            "check the module list against the Lake target")
    artifacts = ROOT / ".lake/build/lib/lean"
    built = sorted(p.stem for p in artifacts.glob("*.olean"))
    require(sources == built, "run lake build QR02 in a clean copy first")
    return sources


def audit(sources):
    lines = run("lake", "env", "lean", "-j2", "-DautoImplicit=false",
                "-DmaxHeartbeats=400000", "QR02Audit.lean")
    modules = sorted(s.split()[1] for s in lines if s.startswith("QRMOD "))
    require(modules == [m for m in sources if m != "QR02Audit"],
            "unexpected modules in the audit")
    require("axioms declared in these modules: []" in lines, "check declared axioms")
    names = (CHECKS / "theorems.txt").read_text(encoding="utf-8").splitlines()
    found = {tuple(s.split()[1:]) for s in lines if s.startswith("QRTHM ")}
    require(sorted({name for _, name in found}) == names and len(names) == 1351,
            "theorem index mismatch")
    printed = [m[1] for s in lines if (m := re.match(
        r"^'(.*?)' (?:depends on axioms:|does not depend on any axioms)", s))]
    require(sorted(printed) == names, "unexpected #print axioms output")
    with (CHECKS / "results.tsv").open(encoding="utf-8", newline="") as f:
        results = list(csv.DictReader(f, delimiter="\t"))
    require(len(results) == 112 and
            {x["Group"] for x in results} == {f"C{i:02d}" for i in range(1, 29)},
            "incomplete result index")
    for row in results:
        key = (row["Module"], row["Declaration"])
        require(key in found, f"unverified module or name {key}")
    for line in lines:
        if line.startswith(("modules:", "axioms used anywhere:", "axioms declared in")):
            print(line)
    print("PASS", len(names), "distinct names,", len(results), "result references")


def replay(sources):
    with tempfile.TemporaryDirectory() as directory:
        listing = Path(directory) / "modules.txt"
        listing.write_text("\n".join(sources) + "\n", encoding="utf-8")
        ENV["QR_MODULE_LIST"] = str(listing)
        lines = run("lake", "env", "lean", "-j2", "checks/Replay.lean")
        checked = [s.split()[-1] for s in lines if s.startswith("REPLAY_OK ")]
        require(checked == sources, "incomplete replay")
        print("PASS", len(checked), "modules replayed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--examples-only", action="store_true")
    flags.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    examples()
    if not args.examples_only:
        modules = project()
        audit(modules)
        if args.replay:
            replay(modules)
