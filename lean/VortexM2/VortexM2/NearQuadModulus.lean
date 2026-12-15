import VortexM2.NearQuadArctan

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

open Hol (top bot)

theorem Admissible.bound (h : Admissible Z) : ‖top Z‖ ≤ 256*‖bot Z‖ := by
  have ht : ‖top Z‖ ≤ 1+‖Z‖ := by
    unfold top
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_I,mul_one]
  have he := pow_le_pow_left₀ (norm_nonneg _) ht 2
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h.nonzero.1)
  rw [Admissible,← Hol.pair,norm_mul] at h
  linarith only [he,h,sq_nonneg (‖Z‖-1)]

theorem atan_le (h : Admissible Z) : ‖Complex.arctan Z‖ ≤ 6 := by
  have ht := norm_pos_iff.mpr h.nonzero.1
  have hb := norm_pos_iff.mpr h.nonzero.2
  have hn : Admissible (-Z) := by simpa only [Admissible,neg_sq,norm_neg] using h
  have hv : ‖bot Z‖ ≤ 256*‖top Z‖ := by
    simpa only [top,bot,neg_mul,sub_neg_eq_add,← sub_eq_add_neg] using hn.bound
  have hu : ‖top Z / bot Z‖ ≤ 256 := by
    rw [norm_div,div_le_iff₀ hb]
    exact h.bound
  have hl : (256:ℝ)⁻¹ ≤ ‖top Z / bot Z‖ := by
    rw [norm_div,le_div_iff₀ hb]
    linarith only [hv]
  have hg := Real.log_le_log (by norm_num) hl
  rw [Real.log_inv] at hg
  have hh := Real.log_le_log ((by norm_num : (0:ℝ)<256⁻¹).trans_le hl) hu
  have hc : Real.log 256 ≤ 8 := by
    rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have he := Hol.log_bound (top Z / bot Z) (b:=8) (by
    rw [abs_le];constructor <;> linarith only [hg,hh,hc])
  rw [Complex.arctan,norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  unfold top bot at he
  linarith only [he]

end
end VortexM2.NearQuad
