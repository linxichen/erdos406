import Std

/-!
The sparse-exponent replay, using a single ternary digit per step.
The executable computes finite counts. The theorem `reject_of_zero`
justifies the pruning for the finite modular model. See SPARSE.md for scope.
-/

namespace Erdos406.Sparse

inductive Mode where
  | balanced
  | ordinary
  deriving BEq, Repr

/-- `scale` points to the output digit to test after choosing this input digit.
The first digit may not be zero. The two other digits cost `fee1` and `fee2`. -/
structure Frame where
  scale : Nat
  zeroOK : Bool
  mul1 : Nat
  mul2 : Nat
  fee1 : Nat
  fee2 : Nat

/-- The unpruned finite model. `Reaches m fs w y z` means some allowed sequence
changes the initial residue y to z modulo m, spending at most w. In particular
this definition imposes no digit constraints on intermediate residues. -/
inductive Reaches (m : Nat) : List Frame → Nat → Nat → Nat → Prop where
  | done {y w} : Reaches m [] w y y
  | zero {f fs w y z} (hz : f.zeroOK = true) (next : Reaches m fs w y z) :
      Reaches m (f :: fs) w y z
  | one {f fs w y z} (hw : f.fee1 ≤ w)
      (next : Reaches m fs (w - f.fee1) (y * f.mul1 % m) z) :
      Reaches m (f :: fs) w y z
  | other {f fs w y z} (hw : f.fee2 ≤ w)
      (next : Reaches m fs (w - f.fee2) (y * f.mul2 % m) z) :
      Reaches m (f :: fs) w y z

/-- Every later move fixes the earlier digits. This property is checked
for the concrete frames of each case, independently of the search. -/
def keeps (m q : Nat) (f : Frame) : Bool :=
  decide (q ∣ m) && (f.mul1 % q == 1 % q) && (f.mul2 % q == 1 % q)

def coherent (m : Nat) : List Frame → Bool
  | [] => true
  | f :: fs => fs.all (keeps m (f.scale * 3)) && coherent m fs

def Clean (fs : List Frame) (z : Nat) : Prop :=
  ∀ f ∈ fs, z / f.scale % 3 ≠ 2

/-- Single-digit exhaustive counter. Each recursion either increments the
prefix length by one or rejects a branch. All arithmetic is unbounded Nat. -/
def count (m : Nat) : List Frame → Nat → Nat → Nat
  | [], _, _ => 1
  | f :: fs, w, y =>
    let a := if f.zeroOK = true ∧ y / f.scale % 3 ≠ 2 then count m fs w y else 0
    let b := if f.fee1 ≤ w then
        let z := y * f.mul1 % m
        if z / f.scale % 3 ≠ 2 then count m fs (w - f.fee1) z else 0
      else 0
    let c := if f.fee2 ≤ w then
        let z := y * f.mul2 % m
        if z / f.scale % 3 ≠ 2 then count m fs (w - f.fee2) z else 0
      else 0
    a + b + c

private theorem fixed {m q v : Nat} (y : Nat) (d : q ∣ m) (h : v % q = 1 % q) :
    y * v % m % q = y % q := by
  rw [Nat.mod_mod_of_dvd _ d, Nat.mul_mod, h, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_mod]

theorem Reaches.stable {m q w y z : Nat} {fs : List Frame}
    (h : Reaches m fs w y z) (ok : fs.all (keeps m q) = true) :
    z % q = y % q := by
  induction h with
  | done => rfl
  | zero _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact ih ok.2
  | one _ _ ih =>
    simp only [List.all_cons, keeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact (ih ok.2).trans (fixed _ ok.1.1.1 ok.1.1.2)
  | other _ _ ih =>
    simp only [List.all_cons, keeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact (ih ok.2).trans (fixed _ ok.1.1.1 ok.1.2)

private theorem splitClean {m w y z : Nat} {f : Frame} {fs : List Frame}
    (h : Reaches m fs w y z) (ok : coherent m (f :: fs) = true)
    (hc : Clean (f :: fs) z) :
    y / f.scale % 3 ≠ 2 ∧ coherent m fs = true ∧ Clean fs z := by
  rw [coherent, Bool.and_eq_true] at ok
  refine ⟨?_, ok.2, fun g hg => hc g (List.mem_cons_of_mem f hg)⟩
  rw [← Nat.mod_mul_right_div_self, ← h.stable ok.1, Nat.mod_mul_right_div_self]
  exact hc f (List.mem_cons_self ..)

theorem Reaches.positive {m w y z : Nat} {fs : List Frame}
    (h : Reaches m fs w y z) (ok : coherent m fs = true)
    (hc : Clean fs z) : 0 < count m fs w y := by
  induction h with
  | done => simp [count]
  | zero hz h ih =>
    obtain ⟨hd, hok, ht⟩ := splitClean h ok hc
    have hp := ih hok ht
    simp only [count, if_pos (And.intro hz hd)]
    omega
  | one hw h ih =>
    obtain ⟨hd, hok, ht⟩ := splitClean h ok hc
    have hp := ih hok ht
    simp only [count, if_pos hw, if_pos hd]
    omega
  | other hw h ih =>
    obtain ⟨hd, hok, ht⟩ := splitClean h ok hc
    have hp := ih hok ht
    simp only [count, if_pos hw, if_pos hd]
    omega

/-- A zero count excludes every allowed sequence ending with a clean window. -/
theorem reject_of_zero {m w y : Nat} {fs : List Frame}
    (ok : coherent m fs = true) (hn : count m fs w y = 0) :
    ∀ z, Reaches m fs w y z → ¬ Clean fs z := by
  intro z h hc
  exact Nat.ne_of_gt (h.positive ok hc) hn

structure Instance where
  modulus : Nat
  frames : List Frame
  baseCost : Nat
  initial : Nat

def Instance.total (i : Instance) (budget : Nat) : Nat :=
  if i.baseCost ≤ budget then
    count i.modulus i.frames (budget - i.baseCost) i.initial
  else 0

def Instance.Excluded (i : Instance) (budget : Nat) : Prop :=
  i.baseCost ≤ budget →
    ∀ z, Reaches i.modulus i.frames (budget - i.baseCost) i.initial z → ¬ Clean i.frames z

theorem Instance.excluded_of_total_zero (i : Instance) (budget : Nat)
    (ok : coherent i.modulus i.frames = true) (hn : i.total budget = 0) :
    i.Excluded budget := by
  intro h
  rw [Instance.total, if_pos h] at hn
  exact reject_of_zero ok hn

def centers : List Int := [0, 2, 8, -1, -3]

def minR (a : Int) : Nat := if a == 8 || a == -1 then 3 else 2

/-- Only used at the five centers in the note. Negative ordinary centers
cause a borrow from the next nonzero digit. -/
def centerFee (kind : Mode) (a : Int) (r : Nat) : Nat :=
  match kind with
  | .balanced => if a == 0 then 0 else if a < 0 then 1 else 2
  | .ordinary =>
    if a < 0 then 2 * r - (if a == -3 then 2 else 0)
    else if a == 8 then 4 else a.natAbs

def cubeMod (m x : Nat) : Nat := x * x * x % m

def liftBy (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => liftBy m k (cubeMod m x)

/-- Powers of g = -2 and its inverse are cubed at each step. The other
digit means -1 for balanced ternary, 2 for ordinary ternary. -/
def buildFrames (m : Nat) (kind : Mode) :
    Nat → Nat → Nat → Nat → Bool → Bool → List Frame
  | 0, _, _, _, _, _ => []
  | n+1, d, u, v, zeroOK, borrow =>
    let f : Frame := {
      scale := d, zeroOK := zeroOK, mul1 := u, mul2 := v
      fee1 := if borrow then 0 else 1
      fee2 := if kind == .balanced || borrow then 1 else 2 }
    f :: buildFrames m kind n (d * 3) (cubeMod m u) (cubeMod m v) true false

def build (kind : Mode) (a : Int) (r p : Nat) : Instance :=
  let m := 3 ^ (r + 1 + p)
  let g := m - 2
  let inv := (m - 1) / 2
  let y := (if a < 0 then inv else g) ^ a.natAbs % m
  let u := liftBy m r g
  let v := if kind == .balanced then liftBy m r inv else u * u % m
  let borrow := kind == .ordinary && a < 0
  { modulus := m, baseCost := centerFee kind a r, initial := y
    frames := buildFrames m kind p (3 ^ (r + 1)) u v false borrow }

def jobs (kind : Mode) (budget p : Nat) : List (Int × Nat) :=
  centers.flatMap fun a =>
    let start := minR a
    let stop := match kind with
      | .balanced => p + 1
      | .ordinary =>
        if a < 0 then (budget + (if a == -3 then 2 else 0)) / 2
        else p - 1
    (List.range' start (stop + 1 - start)).map fun r => (a,r)

-- Tiny kernel controls include vacuous and non-vacuous search results.
theorem jobSizes : (jobs .balanced 16 160).length = 798 ∧
    (jobs .ordinary 18 160).length = 489 := by decide +kernel

theorem borrowedCase : (build .ordinary (-3) 3 7).total 8 = 27 := by decide +kernel

theorem balancedCase : (build .balanced 0 2 10).total 6 = 171 := by decide +kernel

/-- One small finite exclusion, checked entirely by the kernel. -/
theorem smallExclusion : (build .balanced 0 2 16).Excluded 2 := by
  apply Instance.excluded_of_total_zero
  · decide +kernel
  · decide +kernel

def Mode.label : Mode → String
  | .balanced => "balanced"
  | .ordinary => "ordinary"

def Mode.budget : Mode → Nat
  | .balanced => 16
  | .ordinary => 18

def runJobs (kind : Mode) (w p : Nat) (rows : List (Int × Nat))
    (verbose : Bool) : IO Nat := do
  if rows.isEmpty then throw (IO.userError "empty job list")
  let mut total := 0
  let start ← IO.monoMsNow
  for (a,r) in rows do
    let i := build kind a r p
    unless coherent i.modulus i.frames do
      throw (IO.userError s!"failed residue consistency check at a={a}, r={r}")
    let n := i.total w
    total := total + n
    if verbose then
      IO.println s!"{kind.label} a={a} r={r} budget={w} precision={p} survivors={n}"
      (← IO.getStdout).flush
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"{kind.label} cases={rows.length} budget={w} precision={p} survivors={total} ms={elapsed}"
  return total

def controls : IO UInt32 := do
  for (w,p,want) in [(6,10,3478),(7,40,369)] do
    let got ← runJobs .balanced w p (jobs .balanced w p) false
    unless got == want do
      throw (IO.userError s!"balanced control expected {want}, obtained {got}")
  let samples : List (Int × Nat × Nat) :=
    [(0,3,41), (2,3,19), (8,3,6), (-1,3,11), (-3,3,27), (-3,4,0)]
  for (a,r,want) in samples do
    let got ← runJobs .ordinary 8 7 [(a,r)] true
    unless got == want do
      throw (IO.userError s!"ordinary control at {a}, {r} expected {want}, obtained {got}")
  IO.println "Sparse controls passed."
  return 0

def usage : String :=
  "sparse controls\n" ++
  "sparse case MODE CENTER R [BUDGET [PRECISION]]\n" ++
  "sparse range MODE CENTER FIRST_R LAST_R [BUDGET [PRECISION]]\n" ++
  "sparse all MODE [BUDGET [PRECISION]]\n" ++
  "MODE is balanced or ordinary. CENTER is 0, 2, 8, -1 or -3.\n" ++
  "Defaults are budget 16 or 18, precision 160. Large searches can be very slow."

def parseMode : String → Option Mode
  | "balanced" => some .balanced
  | "ordinary" => some .ordinary
  | _ => none

def parseOptions (kind : Mode) (tail : List String) : Option (Nat × Nat) := do
  let (w,p) ← match tail with
    | [] => pure (kind.budget,160)
    | [w] => do pure (← w.toNat?,160)
    | [w,p] => do pure (← w.toNat?, ← p.toNat?)
    | _ => none
  guard (p ≥ 7)
  return (w,p)

def parse (args : List String) : Option (Mode × Nat × Nat × List (Int × Nat)) := do
  match args with
  | "all" :: k :: tail =>
    let kind ← parseMode k
    let (w,p) ← parseOptions kind tail
    return (kind,w,p,jobs kind w p)
  | cmd :: k :: c :: lo :: tail =>
    let kind ← parseMode k
    let a ← c.toInt?
    guard (centers.contains a)
    let first ← lo.toNat?
    let (last, opts) ← match cmd,tail with
      | "case", _ => pure (first, tail)
      | "range", hi :: more => do pure (← hi.toNat?, more)
      | _, _ => none
    guard (first ≥ minR a && first ≤ last)
    let (w,p) ← parseOptions kind opts
    return (kind,w,p,(List.range' first (last+1-first)).map fun r => (a,r))
  | _ => none

def run (args : List String) : IO UInt32 := do
  if args == ["controls"] then return ← controls
  if args == ["--help"] then
    IO.println usage
    return 0
  let some (kind,w,p,rows) := parse args | do
    IO.eprintln usage
    return 2
  let n ← runJobs kind w p rows true
  if n > 0 then
    IO.println "Surviving prefixes require further checks. They are not counterexamples."
    return 1
  return 0

end Erdos406.Sparse

def main (args : List String) : IO UInt32 := Erdos406.Sparse.run args
