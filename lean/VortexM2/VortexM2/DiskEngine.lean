import VortexM2.DensityData2
import VortexM2.DensityData3

namespace VortexM2.Disk
open Density
open Wall (Poly)

def weight : Poly → ℤ
  | [] => 0
  | a::p => (a.natAbs:ℤ) + 2 * weight p

def slope : Poly → ℤ
  | [] => 0
  | _::p => weight p + 2 * slope p

def pair : ℕ → ℤ → ℤ × ℤ
  | 0, v => if v = 0 then (0,0) else (radix, radix)
  | n+1, v =>
    let b := pair n (high v)
    ((last v).natAbs + 2*b.1, b.1 + 2*b.2)

def audit (A : Poly) :=
  let b := pair 96 (compute A 1 (radix-43))
  decide (price A 1 44 < half) && decide (b.1 < half) &&
    decide (2*b.1 ≤ 3*base A) && decide (22*b.2 ≤ base A)

set_option maxRecDepth 8192 in
theorem audit2 : audit a2 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem audit3 : audit a3 = true := by decide +kernel

end VortexM2.Disk
