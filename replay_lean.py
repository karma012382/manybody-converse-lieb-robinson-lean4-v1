"""Replay the Lean 4.37.1 proof with lake, leanchecker, lean4export, and nanoda_bin."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "ManybodyConverse.slot",
    "ManybodyConverse.support",
    "ManybodyConverse.csPencil",
    "ManybodyConverse.reciprocalRoots",
    "ManybodyConverse.csArsinhRoots",
    "ManybodyConverse.logSinhTangent",
    "ManybodyConverse.entropyBound",
    "ManybodyConverse.multichannelGeomMean",
    "ManybodyConverse.multichannelArCoshGap",
    "ManybodyConverse.finrank_hermitianSubspace",
    "ManybodyConverse.extremePoint_rank_le",
    "ManybodyConverse.bipartite_rank5_separator",
    "ManybodyConverse.commutator_unitary_lower",
    "ManybodyConverse.factorial_to_exponential",
    "ManybodyConverse.nonpositive_amplification",
]


def run(cmd, cwd, env, stdout_file=None):
    kwargs = {"cwd": str(cwd), "env": env}
    if os.name == "nt":
        kwargs["creationflags"] = 0x4000
    if stdout_file is not None:
        with open(stdout_file, "wb") as f:
            proc = subprocess.run(cmd, stdout=f, stderr=subprocess.PIPE, **kwargs)
        if proc.returncode != 0:
            sys.stderr.buffer.write(proc.stderr)
            sys.exit(proc.returncode)
        return ""
    proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                          errors="replace", **kwargs)
    if proc.returncode != 0:
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        sys.exit(proc.returncode)
    return proc.stdout + proc.stderr


def main():
    parser = argparse.ArgumentParser(description="Build and kernel-check ManybodyConverse.")
    parser.add_argument("--skip-nanoda", action="store_true",
                        help="skip lean4export + nanoda_bin replay")
    parser.add_argument("--project-dir", default=str(Path(__file__).resolve().parent),
                        help="path to the Lean project root")
    args = parser.parse_args()

    root = Path(args.project_dir).resolve()
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")

    ver = run(["lean", "--version"], root, env).strip()
    print(ver)
    if "4.37.1" not in ver:
        sys.exit("Expected Lean 4.37.1")

    build_out = run(["lake", "build", "ManybodyConverse", "ManybodyConverse.Axioms"], root, env)
    print(build_out)
    if "sorryAx" in build_out or "native_decide" in build_out:
        sys.exit("Forbidden axiom or native_decide detected")

    found = {}
    for line in build_out.splitlines():
        m = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[name] = axs
            if not axs.issubset(STANDARD_AXIOMS):
                sys.exit(f"Non-standard axioms for {name}: {axs}")

    missing = [t for t in EXPECTED_THEOREMS if t not in found]
    if missing:
        sys.exit(f"Missing axiom reports for: {missing}")
    print(f"Axiom check passed for all {len(EXPECTED_THEOREMS)} theorems.")

    run(["lake", "env", "leanchecker", "-v", "--fresh", "ManybodyConverse.Axioms"], root, env)
    print("leanchecker --fresh ManybodyConverse.Axioms: PASS")

    exporter = shutil.which("lean4export") or shutil.which("leanexport")
    if not args.skip_nanoda:
        if not (shutil.which("nanoda_bin") and exporter):
            print(
                "Missing lean4export/leanexport or nanoda_bin (pass --skip-nanoda to skip).",
                file=sys.stderr,
            )
            sys.exit(3)
        with tempfile.TemporaryDirectory(prefix="manybody_converse_nanoda_") as td:
            ex = Path(td) / "manybody_converse.export"
            cfg = Path(td) / "nanoda.json"
            run(["lake", "env", exporter, "ManybodyConverse.Axioms", "--", *EXPECTED_THEOREMS],
                root, env, stdout_file=ex)
            cfg.write_text(json.dumps({
                "export_file_path": str(ex),
                "num_threads": 2,
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }), encoding="utf-8")
            out = run(["nanoda_bin", str(cfg)], root, env)
            print(out.strip())
            print("nanoda_bin replay: PASS")

    print("Lean replay complete (EXIT=0)")


if __name__ == "__main__":
    main()
