import VortexM2.PolarSigned
import VortexM2.FastQTrace

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}

def grid : ℕ := scale * 2^48
def radix : ℕ := grid * FastQ.unit
def full : ℕ := scale * radix
def decode (n : ℤ) := (n:ℝ) / full
def anti (a x : ℝ) := logAnti a x + x*(2+2*Real.log radix)

theorem grid_pos : (0:ℝ) < grid := by unfold grid scale; positivity
theorem radix_pos : (0:ℝ) < radix := by unfold radix grid scale FastQ.unit; positivity
theorem full_pos : (0:ℝ) < full := by unfold full radix grid scale FastQ.unit; positivity

theorem dilate (ha : a ≠ 0) (x : ℝ) :
    raw ((radix:ℝ)*a) ((radix:ℝ)*x) = radix * anti a x := by
  have hp := radix_pos
  have he : 0 < a^2+x^2 := Flat.norm_pos ha x
  rw [raw,mul_pow,mul_pow,←mul_add,Real.log_mul (by positivity) he.ne',
      Real.log_pow,Nat.cast_ofNat,mul_div_mul_left _ _ hp.ne',anti,Primitive.logAnti]
  ring

theorem small_nat (h : (X:ℝ) = radix*x) (hx : |x| ≤ 5*R) :
    X.natAbs ≤ 2^730 := by
  have hp : radix * (5*R) ≤ (2:ℝ)^730 := by
    norm_num [radix,grid,scale,FastQ.unit,R]
  have he : |(X:ℝ)| ≤ (2:ℝ)^730 := by
    rw [h,abs_mul,abs_of_pos radix_pos]
    exact (mul_le_mul_of_nonneg_left hx radix_pos.le).trans hp
  have hv : (X.natAbs:ℝ) ≤ (2:ℝ)^730 := by rw [Int.cast_natAbs, Int.cast_abs]; exact he
  exact_mod_cast hv

theorem small_sum (ha : A.natAbs ≤ 2^730) (hx : X.natAbs ≤ 2^730) :
    A.natAbs*A.natAbs + X.natAbs*X.natAbs < 2^4096 :=
  (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hx hx)).trans_lt (by decide +kernel)

end
end VortexM2.Polar
