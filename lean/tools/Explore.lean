/-! Exploration only (not part of any proof). Definitions copied from Erdos406/Sparse.lean
    because that module already declares `main`. -/
namespace X
inductive Mode where
  | balanced
  | ordinary
  deriving BEq

structure Frame where
  scale : Nat
  zeroOK : Bool
  mul1 : Nat
  mul2 : Nat
  fee1 : Nat
  fee2 : Nat

structure Instance where
  modulus : Nat
  frames : List Frame
  baseCost : Nat
  initial : Nat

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

/-- Length of the longest clean prefix reachable within the budget. -/
def depth (m : Nat) : List Frame → Nat → Nat → Nat
  | [], _, _ => 0
  | f :: fs, w, y =>
    let a := if f.zeroOK = true ∧ y / f.scale % 3 ≠ 2 then 1 + depth m fs w y else 0
    let b := if f.fee1 ≤ w then
        let z := y * f.mul1 % m
        if z / f.scale % 3 ≠ 2 then 1 + depth m fs (w - f.fee1) z else 0
      else 0
    let c := if f.fee2 ≤ w then
        let z := y * f.mul2 % m
        if z / f.scale % 3 ≠ 2 then 1 + depth m fs (w - f.fee2) z else 0
      else 0
    max a (max b c)
end X
open X

def main (args : List String) : IO UInt32 := do
  match args with
  | [k, a, lo, hi, w, p] =>
    let kind := if k == "balanced" then Mode.balanced else Mode.ordinary
    let some a := a.toInt? | return 2
    let some lo := lo.toNat? | return 2
    let some hi := hi.toNat? | return 2
    let some w := w.toNat? | return 2
    let some p := p.toNat? | return 2
    let mut best := 0
    let mut arg := 0
    for r in [lo:hi+1] do
      let i := build kind a r p
      if i.baseCost ≤ w then
        let d := depth i.modulus i.frames (w - i.baseCost) i.initial
        if d > best then
          best := d
          arg := r
    IO.println s!"{k} a={a} r={lo}..{hi} w={w} P={p} maxdepth={best} at r={arg}"
    return 0
  | _ => return 2
