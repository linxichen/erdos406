#!/usr/bin/env python3
"""Proof-producing ordinary digit-sum sweep at any budget and precision.

    python3 verify_budget.py --budget 20 --precision 160 --workers 8

A passing run proves, for even budget w: every n > 8 whose ternary digit sum
is at most w + 1 gives a digit 2 in 2^n. The theorems are written to
Checks/Ordinary<w>P<P>Native/Result.lean. Repeat the command to resume.
Python 3.9+, Lean 4.24.0. Companion of verify.py, which fixes budget 18.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import argparse, os, platform, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
CENTERS = [0, 2, 8, -1, -3]
LIBRARY_MODULES = ["Sparse", "ChunksAt"]  # compiled code the proof blocks run


def min_r(center):
    return 3 if center in (8, -1) else 2


def center_fee(center, r):
    if center < 0:
        return max(2 * r - (2 if center == -3 else 0), 0)
    return 4 if center == 8 else abs(center)


def job_list(budget, precision):
    """Mirror of Erdos406.Sparse.jobs in ordinary mode, used only to plan blocks.
    Lean recomputes the list itself and checks its length."""
    rows = []
    for center in CENTERS:
        if center < 0:
            stop = (budget + (2 if center == -3 else 0)) // 2
        else:
            stop = precision - 1
        rows += [(center, r) for r in range(min_r(center), stop + 1)]
    return rows


def plan_blocks(rows, budget, cap):
    """Group consecutive jobs so that a block costs about one heaviest job.
    The search grows roughly sevenfold for every two units of budget."""
    def cost(job):
        left = budget - center_fee(*job)
        return 7.0 ** (left / 2) if left >= 0 else 0.0
    unit = max(cost(job) for job in rows)
    blocks, start, load = [], 0, 0.0
    for i, job in enumerate(rows):
        c = cost(job)
        if i > start and (load + c > unit or i - start >= cap):
            blocks.append((start, i - start))
            start, load = i, 0.0
        load += c
    blocks.append((start, len(rows) - start))
    return blocks


def join_proof(blocks, budget, precision):
    """A balanced tree of joinAt applications covering the blocks in order."""
    first = blocks[0][0]
    if len(blocks) == 1:
        return f"b{first}"
    half = len(blocks) // 2
    left = sum(n for _, n in blocks[:half])
    right = sum(n for _, n in blocks[half:])
    return (f"(joinAt .ordinary {budget} {precision} {first} {left} {right}\n"
            f"    {join_proof(blocks[:half], budget, precision)}\n"
            f"    {join_proof(blocks[half:], budget, precision)})")


def put(path, text):
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--budget", type=int, required=True, help="even digit-sum budget w, for example 20")
    ap.add_argument("--precision", type=int, required=True, help="number of output digits searched, for example 160")
    ap.add_argument("--workers", type=int, default=2, help="maximum number of concurrent Lean processes")
    ap.add_argument("--block-cap", type=int, default=32, help="largest number of jobs in one block")
    ap.add_argument("--fresh", action="store_true", help="ignore previously compiled proof blocks")
    ap.add_argument("--emit-only", action="store_true", help="write the Lean sources without running them")
    ap.add_argument("--kernel", action="store_true", help="use decide +kernel, far slower")
    ap.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if not 1 <= args.workers <= 64:
        ap.error("choose between 1 and 64 workers")
    if args.budget < 0 or args.budget % 2:
        ap.error("the budget must be even, so that parity gives budget + 2")
    if args.precision < 6:
        ap.error("the reduction needs precision at least 6")
    os.chdir(ROOT)
    w, p = args.budget, args.precision

    rows = job_list(w, p)
    blocks = plan_blocks(rows, w, args.block_cap)
    label = f"Ordinary{w}P{p}" + ("Kernel" if args.kernel else "Native")
    namespace = "Erdos406.Checks." + label
    method = "decide +kernel" if args.kernel else "native_decide"
    folder = Path("Checks") / label
    folder.mkdir(exist_ok=True, parents=True)

    def source(start):
        return folder / f"Block{start:04d}.lean"

    for start, length in blocks:
        put(source(start), f"""import Erdos406.ChunksAt
open Erdos406.Sparse
namespace {namespace}
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem b{start} : chunkAt .ordinary {w} {p} {start} {length} = true := by {method}
end {namespace}
""")
    imports = "".join(f"import Checks.{label}.Block{start:04d}\n" for start, _ in blocks)
    final = folder / "Result.lean"
    put(final, imports + f"""import Erdos406.Budget

open Erdos406 Erdos406.Sparse
namespace {namespace}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem allChecked : sweepAt .ordinary {w} {p} = true :=
  finishAt .ordinary {w} {p} {len(rows)} (by decide +kernel)
    {join_proof(blocks, w, p)}

/-- An exponent above 8 whose power of two has no ternary digit 2
    has ternary digit sum at least {w + 2}. -/
theorem digitSum{w + 2} {{n : Nat}} (hn : 8 < n) (hx : ¬ Weights.HasTwo n) :
    {w + 2} ≤ Weights.ordinary n :=
  ordinary_ge_of_sweep {w} {p} (by decide) (by decide) allChecked hn hx

/-- The same result with the digit 2 as the conclusion. -/
theorem digitTwo (n : Nat) (hn : 8 < n) (hs : Weights.ordinary n ≤ {w + 1}) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 :=
  hasTwo_of_sweep {w} {p} (by decide) (by decide) allChecked n hn hs

/-- Where the digit 2 is: within {p} places above the index r of a center decomposition. -/
theorem localBound (n r t : Nat) (he : n % 2 = 0) (ht : t % 3 ≠ 0)
    (hw : Weights.ordinary n ≤ {w})
    (hc : (∃ a : Nat, Weights.PositiveCenter n r t a) ∨
          (∃ b : Nat, Weights.NegativeCenter n r t b)) :
    ∃ q : Nat, r < q ∧ q ≤ r + {p} ∧ trit n q = 2 :=
  ordinary_bound_at {w} {p} (by decide) (excludedAt .ordinary {w} {p} allChecked) n r t he ht hw hc

#print axioms allChecked
#print axioms digitSum{w + 2}
#print axioms digitTwo
#print axioms localBound
end {namespace}
""")
    if args.emit_only:
        print(f"Wrote {len(blocks)} blocks for {len(rows)} jobs and {final}")
        return

    if not args.inside:
        targets = ["Erdos406.Budget"]
        targets.append("Erdos406.ChunksAt" if args.kernel else "Erdos406.ChunksAt:dynlib")
        subprocess.run(["lake", "build"] + targets, check=True)
        os.execvp("lake", ["lake", "env", sys.executable, str(Path(__file__).resolve()),
                           *sys.argv[1:], "--inside"])

    art = Path(".lake/build/lib/lean")
    (art / folder).mkdir(exist_ok=True, parents=True)
    lean = ["lean", "-s", "65536"]
    if not args.kernel:
        for name in LIBRARY_MODULES:
            stem = "Erdos406_" + name
            libs = [q for q in art.glob("*" + stem + ".*") if q.suffix in (".so", ".dylib", ".dll")]
            if len(libs) != 1:
                raise RuntimeError("Expected one Lake dynamic library for " + stem)
            lean.append("--load-dynlib=" + str(libs[0].resolve()))
    base = platform.platform() + subprocess.check_output(["lean", "--version"], text=True)
    for name in LIBRARY_MODULES:
        base += digest(Path("Erdos406") / (name + ".lean"))

    def compile_one(path, cache):
        out = art / path.with_suffix(".olean")
        stamp = out.with_suffix(".digest")
        key = sha256((base + digest(path)).encode()).hexdigest()
        if cache and not args.fresh and out.exists() and stamp.exists() \
                and stamp.read_text() == key + digest(out):
            return "cached"
        stamp.unlink(missing_ok=True)
        subprocess.run(lean + ["-o", str(out), str(path)], check=True)
        stamp.write_text(key + digest(out))
        return "checked"

    begin = time.monotonic()
    print(f"{label}: {len(rows)} jobs in {len(blocks)} blocks on {args.workers} workers. "
          f"Proof mode: {method}.", flush=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        work = {pool.submit(compile_one, source(start), True): (start, length)
                for start, length in blocks}
        try:
            for done, future in enumerate(as_completed(work), 1):
                start, length = work[future]
                status = future.result()
                print(f"[{done}/{len(blocks)}] {status} jobs {start}..{start + length - 1} "
                      f"({time.monotonic() - begin:.0f}s)", flush=True)
        except BaseException:
            for future in work:
                future.cancel()
            raise
    compile_one(final, False)
    print(f"PASS: {final} ({time.monotonic() - begin:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
