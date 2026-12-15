import VortexM2.ArchLow

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

theorem log_line (ha : 0 < a) (hb : 0 < b) :
    (Real.log a-Real.log b)*b ≤ a-b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at h
  linarith

theorem chord_log (ha : 0 < a) (hu : u ∈ Icc 0 1) (hw : u ≤ w) :
    u*(Real.log (a+1)-Real.log a) ≤ Real.log (a+w)-Real.log a := by
  have h := add_pos_of_pos_of_nonneg ha hu.1
  have hh := mul_le_mul_of_nonneg_left (log_line ha h) (sub_nonneg.mpr hu.2)
  have hh' := mul_le_mul_of_nonneg_left (log_line (add_pos ha zero_lt_one) h) hu.1
  have he := Real.log_le_log h (add_le_add_left hw a)
  apply le_of_mul_le_mul_right _ h
  linarith only [hh,hh',mul_le_mul_of_nonneg_right he h.le]

theorem sinh_cost (hv : 0 ≤ v) : Real.sinh v ≤ v*Real.cosh v := by
  have h := Edge.growth (f := Real.sinh) (g := fun x => x*Real.cosh x) hv (by
    intro x hx
    refine ⟨_,_,Real.hasDerivAt_sinh x,(hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x),?_⟩
    linarith only [mul_nonneg hx.1 (Real.sinh_nonneg_iff.mpr hx.1)])
  simpa using h

theorem cosh_cost (hv : 0 ≤ v) : Real.cosh v-1 ≤ v^2/2*Real.cosh v := by
  have h := Edge.growth (f := Real.cosh) (g := fun x => x^2/2*Real.cosh x) hv (by
    intro x hx
    refine ⟨_,_,Real.hasDerivAt_cosh x,((hasDerivAt_pow 2 x).div_const 2).mul
      (Real.hasDerivAt_cosh x),?_⟩
    norm_num
    linarith only [sinh_cost hx.1,mul_nonneg (sq_nonneg x) (Real.sinh_nonneg_iff.mpr hx.1)])
  simpa using h

def tail (v : ℝ) := 2/3-2*Real.log v
def cutback (v : ℝ) := Real.log (Real.cosh v) - Real.log (kernelN 0 v)

theorem tail_le (hv : 0 < v) : tail v ≤ cutback v := by
  have h := kernelN_angle_pos hv.ne' 0
  have hl := Real.log_le_log h (show kernelN 0 v ≤ v^2/2*Real.cosh v by
    rw [kernelN,Real.cos_zero]; exact cosh_cost hv.le)
  rw [Real.log_mul (by positivity) (Real.cosh_pos _).ne',Real.log_div (by positivity)
    (by norm_num : (2:ℝ) ≠ 0),Real.log_pow] at hl
  push_cast at hl
  unfold tail cutback
  linarith only [hl,two_thirds_lt_log_two]

theorem cutback_le (hv : 0 < v) (hu : u ∈ Icc 0 1) (hs : u ≤ 1+Real.cos s) :
    u * cutback v ≤ Real.log (Real.cosh v+Real.cos s)-Real.log (kernelN 0 v) := by
  have h := chord_log (kernelN_angle_pos hv.ne' 0) hu hs
  rw [show kernelN 0 v+1 = Real.cosh v by rw [kernelN,Real.cos_zero];ring,
    show kernelN 0 v+(1+Real.cos s) = Real.cosh v+Real.cos s by rw [kernelN,Real.cos_zero];ring] at h
  exact h

end
end VortexM2.Arch
