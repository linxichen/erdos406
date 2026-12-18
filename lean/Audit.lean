import Erdos406
open Erdos406

/- The statements are printed as well as the axiom lists. An axiom list
   alone would not disclose the hypotheses of a conditional theorem. -/
#check middleIndexBound
#check optimalConstant
#check equality_iff
#check threePowers_congruent
#check singleFirst
#check sharpWitness
#print axioms middleIndexBound
#print axioms optimalConstant
#print axioms equality_iff
#print axioms threePowers_congruent
#print axioms singleFirst
#print axioms sharpWitness
#print axioms ordinaryFirst
#print axioms balancedFirst
#print axioms balancedWeight16
#print axioms ordinarySum18
#print axioms ordinaryOffsetLowerBound
#print axioms balancedOffsetLowerBound

#check Sparse.signed18
#check Sparse.balanced18
#check Sparse.balanced160_bound
#check Sparse.ordinary20_at122
#check Sparse.ordinary122_bound
#check Sparse.ordinary122_sharp
#print axioms Sparse.signed18
#print axioms Sparse.balanced18
#print axioms Sparse.balanced160_bound
#print axioms Sparse.ordinary20_at122
#print axioms Sparse.ordinary122_bound
#print axioms Sparse.ordinary122_sharp

/-- Concrete checks of the sharpness example, independent of the general theorem. -/
example : 3^20 + 3^23 + 3^29 - 1 = 68728007328110 := by decide +kernel
example : FirstAt 68728007328110 48 := sharpWitness
example : FirstAt (3^1000-1) 1005 := singleFirst 1000 (by decide)
