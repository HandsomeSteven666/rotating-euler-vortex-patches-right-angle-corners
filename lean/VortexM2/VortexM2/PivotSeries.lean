import VortexM2.PivotLog

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def moment (n : ℕ) (z : ℝ) := ∫ u in (0:ℝ)..1, u^(n+1)/(1-u*z)
def series (n : ℕ) (z : ℝ) := ∑ i ∈ Finset.range n, z^i / ((i:ℝ)+2)

theorem monomial (n : ℕ) : (∫ u in (0:ℝ)..1, u^(n+1)) = 1/((n:ℝ)+2) := by
  rw [integral_pow]
  simp
  ring

theorem moment_int (n : ℕ) (hz : z < 1) :
    IntervalIntegrable (fun u => u^(n+1)/(1-u*z)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (continuousOn_id.pow _).div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
    (fun _ hu => (positive hz hu).ne')

theorem recurrence (n : ℕ) (hz : z < 1) :
    moment n z = 1/((n:ℝ)+2) + z*moment (n+1) z := by
  have hi : IntervalIntegrable (fun u : ℝ => u^(n+1)) volume 0 1 :=
    (continuous_id'.pow _).intervalIntegrable _ _
  rw [moment,moment,← monomial,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi ((moment_int (n+1) hz).const_mul _)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hp := positive hz hu
  dsimp only
  field_simp
  ring

theorem series_id (n : ℕ) (hz : z < 1) :
    rem z = series n z + z^n * moment n z := by
  induction n with
  | zero => simp [series,rem,moment]
  | succ n ih =>
    rw [ih,recurrence n hz,series,series,Finset.sum_range_succ,pow_succ]
    ring

theorem error_bound (n : ℕ) (hz : z < 1) :
    |rem z - series n z| ≤ |z|^n / (((n:ℝ)+2)*(1-max 0 z)) := by
  have hp : 0 < 1-max 0 z := sub_pos.mpr (max_lt zero_lt_one hz)
  have hl : 0 ≤ moment n z :=
    intervalIntegral.integral_nonneg zero_le_one fun _ hu =>
      div_nonneg (pow_nonneg hu.1 _) (positive hz hu).le
  have hi : IntervalIntegrable (fun u : ℝ => u^(n+1)) volume 0 1 :=
    (continuous_id'.pow _).intervalIntegrable _ _
  have hu : moment n z ≤ ∫ u in (0:ℝ)..1, u^(n+1)/(1-max 0 z) := by
    apply intervalIntegral.integral_mono_on zero_le_one (moment_int n hz) (hi.div_const _)
    intro u hu
    apply div_le_div_of_nonneg_left (pow_nonneg hu.1 _) hp (sub_le_sub_left _ _)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.1).trans
      (mul_le_of_le_one_left (le_max_left _ _) hu.2)
  rw [intervalIntegral.integral_div,monomial] at hu
  rw [series_id n hz,add_sub_cancel_left,abs_mul,abs_pow,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |z|^n)).trans_eq (by rw [div_div,← mul_div_assoc,mul_one])

end
end VortexM2.Pivot
