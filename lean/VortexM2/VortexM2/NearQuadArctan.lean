import VortexM2.NearQuadCone

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

open Hol (top bot)

def Admissible (Z : ℂ) := 1+‖Z‖^2 ≤ 128*‖1+Z^2‖

theorem Fit.ratio (h : Fit V X) : Admissible (X/V) := by
  have he : ‖V‖^2+‖X‖^2 ≤ 128*‖V^2+X^2‖ := by
    have hl := Complex.re_le_norm (V^2+X^2)
    rw [Complex.add_re] at hl
    have hx := h.height
    have hv := h.axis
    unfold Cone at hx hv
    linarith only [hx,hv,hl]
  have hf : 1+(X/V)^2 = (V^2+X^2)/V^2 := by
    have hp := h.ne
    field_simp
  rw [Admissible,hf,norm_div,norm_div,div_pow,norm_pow,← mul_div_assoc,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr h.ne) 2),add_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.mpr h.ne).ne')]
  exact he

theorem Fit.re_zero (h : Fit V X) (hz : (X/V).re = 0) : X/V = 0 := by
  have he := h.height.pos
  rw [← div_mul_cancel₀ X h.ne,mul_pow,Complex.mul_re,pow_two (X/V),
    Complex.mul_re,Complex.mul_im,hz] at he
  have hi : (X/V).im = 0 := by
    by_contra hn
    have hh := mul_pos (sq_pos_of_ne_zero hn) h.positive
    linarith only [he,hh]
  exact Complex.ext hz hi

theorem Admissible.nonzero (h : Admissible Z) : top Z ≠ 0 ∧ bot Z ≠ 0 := by
  have ht : 0 < ‖1+Z^2‖ := by
    unfold Admissible at h
    linarith only [h,sq_nonneg ‖Z‖]
  exact mul_ne_zero_iff.mp (by rw [Hol.pair];exact norm_pos_iff.mp ht)

theorem branch (h : Fit V X) : top (X/V) / bot (X/V) ∈ Complex.slitPlane := by
  by_cases hz : (X/V).re = 0
  · rw [h.re_zero hz]
    simp [top,bot]
  have hn := (Complex.normSq_pos.mpr h.ratio.nonzero.2).ne'
  have he (Z : ℂ) : (top Z / bot Z).im = 2*Z.re / Complex.normSq (bot Z) := by
    rw [Complex.div_im,← sub_div]
    congr 1
    simp [top,bot,Complex.mul_re,Complex.mul_im]
    ring
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
    rw [he];exact div_ne_zero (mul_ne_zero two_ne_zero hz) hn))

theorem atan_holo (h : Fit V X) : AnalyticAt ℂ Complex.arctan (X/V) := by
  have ht : AnalyticAt ℂ top (X/V) := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hb : AnalyticAt ℂ bot (X/V) := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact analyticAt_const.mul ((analyticAt_clog (branch h)).comp (f:=fun z => top z / bot z)
    (ht.div hb h.ratio.nonzero.2))

end
end VortexM2.NearQuad
