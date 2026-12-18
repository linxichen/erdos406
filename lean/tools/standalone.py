"""Make a single-file edition of the kernel-only three-power proof."""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
parts=['Power','Period','Shift','Scale','ScaleOdd','ScaleEven','Weights','Witness','Finite']
parts += [f'Rows/Batch{i}' for i in range(8)]
parts += ['Tables','Triple']
s="""import Std

/-!
# A sharp ternary-digit theorem for three powers of three minus one

Standalone Lean 4.24.0 source. To check, run lean Erdos406Triple.lean.
No project imports or native computation are required. The main statements
and axiom audit are at the end. See the accompanying project for the
two separate sparse search reductions.

The argument follows the modular lifting approach of P. Ullberg and M. Audric.
The comparison target is the three-power problem in Y. Yu, aiXiv 2612.02173.
-/

"""
def clean(f):
    lines=f.read_text().splitlines()
    return '\n'.join(t for t in lines if not t.startswith('import ')).strip()
for name in parts:
    s+=f"-- {name}\nsection\n"+clean(root/'Erdos406'/(name+'.lean'))+'\nend\n\n'
s+='namespace Erdos406\n'+clean(root/'Erdos406.lean').split('namespace Erdos406\n')[1]
s+="""

open Erdos406
#check middleIndexBound
#check optimalConstant
#check equality_iff
#print axioms middleIndexBound
#print axioms optimalConstant
#print axioms equality_iff
#print axioms threePowers_congruent
#print axioms sharpWitness
#print axioms singleFirst
"""
(root/'Erdos406Triple.lean').write_text(s,encoding='utf-8')
