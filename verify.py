"""Verify the source closure, audit the declarations and replay PaperII.Final."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PACKAGES = ROOT / ".lake" / "packages"
PAPER_I = PACKAGES / "continuum_aleph3"
TARGET = "PaperII.Final"
AUDIT = "AuditPaperII"
IMPORT = re.compile(r"^(?:(?:public|meta|private) )*import +([\w.]+)", re.M)
LIBRARIES = {"Init", "Std", "Lean", "Mathlib", "Batteries"}
PARENT_ROOTS = {"Continuum", "Flypitch4", "CardinalProof"}
LOCAL_ROOTS = {"Moore", "Neutral", "PaperII", AUDIT}


def run(args, env=None):
    result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
    report = result.stdout + result.stderr
    if result.returncode:
        raise SystemExit(f"{args[0]} failed ({result.returncode})\n{report}")
    return report


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dependencies():
    entries = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    paths = []
    for entry in entries:
        path = PACKAGES / entry["name"]
        if not (path / ".git").exists():
            raise SystemExit(f"Missing {entry['name']}. Run 'lake exe cache get' first.")
        rev = run(["git", "-C", str(path), "rev-parse", "HEAD"]).strip()
        if rev != entry["rev"]:
            raise SystemExit(f"Dependency revision mismatch for {entry['name']}")
        if path != PAPER_I:
            paths.append(path / ".lake/build/lib/lean")
    return paths


def closure():
    """Find the exact set of proof inputs from both repositories."""
    graph, files = {}, {}

    def visit(name):
        prefix = name.partition(".")[0]
        if prefix in LIBRARIES or name in files:
            return
        if prefix not in PARENT_ROOTS | LOCAL_ROOTS:
            raise SystemExit("Unknown module " + name)
        base = PAPER_I if prefix in PARENT_ROOTS else ROOT
        path = base / (name.replace(".", "/") + ".lean")
        files[name] = (base, path)
        deps = IMPORT.findall(path.read_text(encoding="utf-8"))
        for dep in deps:
            visit(dep)
        graph[name] = [dep for dep in deps if dep in files]

    visit(TARGET)
    proof = set(files)
    visit(AUDIT)
    if len(proof) != 1600 or set(files) != proof | {AUDIT}:
        raise SystemExit("Unexpected proof or audit closure")
    return files, graph


def check_sources(files):
    rows = {}
    for _, path in files.values():
        key = path.relative_to(ROOT).as_posix()
        rows[key] = sha(path.read_bytes())
    expected = (ROOT / "SOURCES.sha256").read_bytes()
    actual = "".join(f"{rows[p]}  {p}\n" for p in sorted(rows)).encode()
    if actual != expected:
        delta = set(actual.splitlines()) ^ set(expected.splitlines())
        raise SystemExit("Source manifest mismatch:\n" + "\n".join(
            row.decode() for row in sorted(delta)[:10]))
    return sha(actual)


def check_report(report, files):
    lines = report.splitlines()
    modules = {s[7:] for s in lines if s.startswith("SOURCE ")}
    if modules != set(files) - {AUDIT}:
        raise SystemExit("Imported modules differ from the verified sources")
    text = "\n".join(s for s in lines if not s.startswith("SOURCE "))
    expected = re.findall(r"^#print axioms ([\w.]+)", files[AUDIT][1].read_text(), re.M)
    if "Audited 38896 declarations in 1600 modules." not in text or len(expected) != 16:
        raise SystemExit("Unexpected audit counts")
    for name in expected:
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in text:
            raise SystemExit("Unexpected or missing axiom report for " + name)
    print(text, flush=True)


def build(files, graph, env, out, jobs):
    def compile_one(name):
        base, src = files[name]
        obj = out / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-j2"]
        if name.startswith("PaperII.") or name in {AUDIT, "CardinalProof"}:
            flags.extend(["-DautoImplicit=false", "-DwarningAsError=true"])
        log = run(["lean", *flags, "--root=" + str(base), "-o", str(obj), str(src)], env)
        if "declaration uses " in log and "sorry" in log:
            raise SystemExit("Incomplete declaration in " + name)
        return log

    order = TopologicalSorter(graph)
    order.prepare()
    pending, count, report = {}, 0, ""
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(compile_one, name)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED)[0]:
                name = pending.pop(task)
                result = task.result()
                if name == AUDIT:
                    report = result
                order.done(name)
                count += 1
                if count % 100 == 0 or count == len(graph):
                    print(f"[{time.monotonic()-start:.1f}s] Built {count}/{len(graph)}", flush=True)
    check_report(report, files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="Check pins and all source hashes")
    mode.add_argument("--audit-only", action="store_true", help="Audit a completed Lake build")
    parser.add_argument("--jobs", type=int, default=4, help="Concurrent Lean processes in a clean build")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    upstream = dependencies()
    files, graph = closure()
    digest = check_sources(files)
    print(f"Verified {len(files)} inputs. SHA-256 of SOURCES.sha256: {digest}", flush=True)
    if args.sources_only:
        return
    if args.audit_only:
        report = run(["lake", "env", "lean", "-DautoImplicit=false",
                      "-DwarningAsError=true", "AuditPaperII.lean"])
        check_report(report, files)
    else:
        toolchain = Path(run(["lean", "--print-prefix"]).strip())
        with TemporaryDirectory(prefix="verify-", dir=ROOT / ".lake") as tmp:
            out = Path(tmp)
            env = dict(os.environ, PATH=str(toolchain / "bin") + os.pathsep + os.environ["PATH"],
                       LEAN_PATH=os.pathsep.join(map(str, [out, *upstream])))
            print(run(["lean", "--version"], env).strip(), flush=True)
            build(files, graph, env, out, args.jobs)
            print(run(["leanchecker", "--fresh", "--verbose", TARGET], env).strip(), flush=True)
            print("Fresh kernel replay passed.", flush=True)
    if check_sources(files) != digest:
        raise SystemExit("Sources changed during verification")
    print("Rechecked all proof and audit sources.")


if __name__ == "__main__":
    main()
