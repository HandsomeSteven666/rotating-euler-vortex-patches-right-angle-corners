import VortexM2.PolarAngle
import VortexM2.PolarLog

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}

def atom (a x : ℕ) := x * logNat (a*a+x*x) + 2*a * atan x a

def signed (a x : ℤ) : ℤ :=
  if x < 0 then -(atom a.natAbs x.natAbs : ℤ) else atom a.natAbs x.natAbs

def raw (a x : ℝ) := x * Real.log (a^2+x^2) + 2*a*Real.arctan (x/a)

theorem atom_error (ha : 0 < a') (ht : a'*a'+n*n < 2^4096) :
    |raw a' n - (atom a' n:ℝ)/scale| ≤ ((n:ℝ)+2*a') * (1/2^212) := by
  have hh := log_error (Nat.add_pos_left (Nat.mul_pos ha ha) _) ht
  clear ht
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,←sq,←sq] at hh
  have hx := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)
  have hu := mul_le_mul_of_nonneg_left (atan_error n ha) (by positivity : (0:ℝ) ≤ 2*a')
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul] at hx
  simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hx
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*a'),← abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*a')] at hu
  rw [raw,atom]
  push_cast
  rw [add_div,add_sub_add_comm, mul_div_assoc, mul_div_assoc (2*(a':ℝ)),
    ← mul_sub, ← mul_sub, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hu)

theorem raw_neg (a x : ℝ) : raw a (-x) = -raw a x := by
  rw [raw,raw,neg_sq,neg_div,Real.arctan_neg]
  ring

theorem raw_abs (a x : ℝ) : raw |a| x = raw a x := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,raw,raw,neg_sq,div_neg,Real.arctan_neg]
    ring

end
end VortexM2.Polar
