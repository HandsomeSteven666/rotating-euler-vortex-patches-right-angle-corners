import Lean.Elab.Term
import VortexM2.PackedRowKernel

/-! Compact signed literals. The elaborator emits a single natural literal
and an ordinary kernel-reducible decoder. It never generates proofs.
The raw decimal inputs remain visible and are regression-tested independently. -/
namespace VortexM2.Packed

def extract : Nat → Nat → List Int
  | 0, _ => []
  | n+1, r => (Int.ofNat (r % radix) - Int.ofNat bias) :: extract n (r / radix)

def unpack128 (r : Nat) : Array Int := (extract 128 r).toArray

open Lean
elab "row128% " xs:str : term => do
  let parts := xs.getString.splitOn ","
  unless parts.length == 128 do throwError "expected exactly 128 integers"
  let mut r := 0
  for part in parts.reverse do
    let some n := part.toInt? | throwError "invalid signed integer"
    unless toString n == part do throwError "noncanonical integer"
    let w := n + Int.ofNat bias
    unless 0 ≤ w && w < Int.ofNat radix do throwError "signed entry out of range"
    r := r * radix + w.toNat
  return mkApp (mkConst ``unpack128) (mkRawNatLit r)

theorem extract_length (n r : Nat) : (extract n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [extract,ih]

theorem unpack_size (r : Nat) : (unpack128 r).size = 128 := by
  simp only [unpack128,List.size_toArray,extract_length]

#print axioms unpack_size
end VortexM2.Packed
