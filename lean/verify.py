#!/usr/bin/env python3
"""Resumable local proofs of the two expensive Boolean checks. Python 3.9+, Lean 4.24.0."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import argparse, time, subprocess, sys, os, platform

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("task", choices=("smoke","ordinary","balanced"))
ap.add_argument("--workers", type=int, default=2, help="maximum number of concurrent Lean processes")
ap.add_argument("--block", type=int, help="run only the block starting at this zero-based job index")
ap.add_argument("--fresh",action="store_true",help="ignore previously compiled proof blocks")
ap.add_argument("--emit-only",action="store_true",help="write the optional Lean sources without running them")
ap.add_argument("--kernel",action="store_true",help="use decide +kernel, extremely slow for full sweeps")
ap.add_argument("--inside",action="store_true",help=argparse.SUPPRESS)
args=ap.parse_args()
if not 1 <= args.workers <= 64: ap.error("choose between 1 and 64 workers")
kind = 'balanced' if args.task=='balanced' else 'ordinary'
p = 160 if kind=='balanced' else 122
label = args.task.capitalize() + ('Kernel' if args.kernel else 'Native')
folder = Path('Checks')/label
folder.mkdir(exist_ok=True,parents=True)
# Smaller blocks at expensive centers limit the cost of a restart.
if args.task=='ordinary':
    spans=[(0,120,2),(120,240,12),(240,359,24),(359,375,16)]
elif args.task=='balanced':
    spans=[(0,160,1),(160,320,2),(320,479,2),(479,638,1),(638,798,1)]
else:
    # Last ordinary job is center -3, r=10. This does not prove the full sweep.
    spans=[(373,374,1),(374,375,1)]
blocks=[(i,min(step,end-i)) for start,end,step in spans for i in range(start,end,step)]
if args.block is not None and args.block not in dict(blocks):ap.error("no block starts at that job index")
method="decide +kernel" if args.kernel else "native_decide"
ns='Erdos406.Checks.'+label
def put(f,s):
    if not f.exists() or f.read_text(encoding='utf-8')!=s:
        f.write_text(s,encoding='utf-8')
def src(start):return folder/f'Block{start:04d}.lean'
def mkproof(bs):
    i,n = bs[0][0],sum(b[1] for b in bs)
    if len(bs)==1:return f'b{i}'
    k=len(bs)//2
    left=sum(b[1] for b in bs[:k])
    return f'(join .{kind} {p} {i} {left} {n-left}\n    {mkproof(bs[:k])}\n    {mkproof(bs[k:])})'
for i,n in blocks:
    put(src(i), f'''import Erdos406.Chunks
open Erdos406.Sparse
namespace {ns}
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem b{i} : chunk .{kind} {p} {i} {n} = true := by {method}
end {ns}
''')
imports=''.join(f'import Checks.{label}.Block{i:04d}\n' for i,n in blocks)
final=folder/'Result.lean'
body=imports+('import Erdos406.Results\n' if args.task!='smoke' else '')+f'''
open Erdos406 Erdos406.Sparse
namespace {ns}
set_option maxRecDepth 65536
set_option maxHeartbeats 0
'''
if args.task=='smoke':
    body+=f'''theorem smoke : chunk .ordinary 122 373 2 = true :=
  {mkproof(blocks)}
#print axioms smoke
'''
else:
    count=sum(n for i,n in blocks)
    body+=f'''theorem allChecked : sweep .{kind} {p} = true :=
  finish .{kind} {p} {count} (by decide +kernel)
    {mkproof(blocks)}
#print axioms allChecked
'''
    if args.task=='ordinary':
        body+='''
theorem digitSum20 {n : Nat} (hn : 8 < n) (hx : ¬ Weights.HasTwo n) :
    20 ≤ Weights.ordinary n :=
  ordinary20_at122 allChecked hn hx

theorem sharp122 : ZeroCenterBound Weights.ordinary 18 122 ∧
    ∀ C, ZeroCenterBound Weights.ordinary 18 C → 122 ≤ C :=
  ordinary122_sharp (excluded .ordinary 122 allChecked)
#print axioms digitSum20
#print axioms sharp122
'''
    else:
        body+='''
theorem signedWeight18 {n : Nat} (hn : 8 < n) (hx : ¬ Weights.HasTwo n) :
    18 ≤ Weights.balanced n := balanced18 allChecked hn hx

theorem signedTerms18 {n : Nat} (hn : 8 < n) (hx : ¬ Weights.HasTwo n)
    (pos neg : List Nat) (he : n + Weights.powSum neg = Weights.powSum pos) :
    18 ≤ pos.length + neg.length := signed18 allChecked hn hx pos neg he
#print axioms signedWeight18
#print axioms signedTerms18
'''
body+=f'end {ns}\n'
put(final,body)
if args.emit_only:
    print(f'Wrote {len(blocks)} blocks and {final}');sys.exit(0)
if not args.inside:
    targets=['Erdos406.Chunks' if args.kernel else 'Erdos406.Chunks:dynlib']
    if args.task!='smoke':targets.append('Erdos406.Results')
    subprocess.run(['lake','build']+targets,check=True)
    os.execvp('lake',['lake','env',sys.executable,str(Path(__file__).resolve()),*sys.argv[1:],'--inside'])

art=Path('.lake/build/lib/lean')
(art/folder).mkdir(exist_ok=True,parents=True)
lean=['lean','-s','65536']
if not args.kernel:
    for stem in ['Erdos406_Sparse','Erdos406_Chunks']:
        libs=[q for q in art.glob('*'+stem+'.*') if q.suffix in ('.so','.dylib','.dll')]
        if len(libs)!=1:raise RuntimeError('Expected one Lake dynamic library for '+stem)
        lean+=['--load-dynlib='+str(libs[0].resolve())]
def digest(f):return sha256(f.read_bytes()).hexdigest()
base=platform.platform()+subprocess.check_output(['lean','--version'],text=True)
for name in ['Sparse','Chunks']:
    base+=digest(Path('Erdos406')/(name+'.lean'))
def compile_one(f,cache):
    out=art/f.with_suffix('.olean')
    stamp=out.with_suffix('.digest')
    key=sha256((base+digest(f)).encode()).hexdigest()
    if cache and not args.fresh and out.exists() and stamp.exists() and stamp.read_text()==key+digest(out):
        return 'cached'
    stamp.unlink(missing_ok=True)
    subprocess.run(lean+['-o',str(out),str(f)],check=True)
    stamp.write_text(key+digest(out))
    return 'checked'
start=time.monotonic()
if args.block is not None:
    i=args.block
    print(f'{label}: checking a single block from job {i} only.', flush=True)
    status=compile_one(src(i),True)
    print(f'PARTIAL: {status} jobs {i}..{i+dict(blocks)[i]-1} ({time.monotonic()-start:.0f}s). No sweep theorem requested.')
    sys.exit(0)
print(f'{label}: {len(blocks)} blocks on {args.workers} workers. Proof mode: {method}.',flush=True)
with ThreadPoolExecutor(max_workers=args.workers) as ex:
    work={ex.submit(compile_one,src(i),True):(i,n) for i,n in blocks}
    try:
        for ix,future in enumerate(as_completed(work),1):
            i,n=work[future]
            status=future.result()
            print(f'[{ix}/{len(blocks)}] {status} jobs {i}..{i+n-1} ({time.monotonic()-start:.0f}s)',flush=True)
    except BaseException:
        for future in work:future.cancel()
        raise
compile_one(final,False)
print(f'PASS: {final} ({time.monotonic()-start:.0f}s)',flush=True)
