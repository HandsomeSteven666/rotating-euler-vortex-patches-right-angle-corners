import VortexM2.BoundaryLogCompensate

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

theorem log_ratio {v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0)
    (hh : v.arg-z.arg ∈ Ioc (-Real.pi) Real.pi) :
    Complex.log v - Complex.log z = Complex.log (v/z) := by
  have h : (Complex.log v-Complex.log z).im ∈ Ioc (-Real.pi) Real.pi := by
    rwa [Complex.sub_im,Complex.log_im,Complex.log_im]
  conv => rhs; rw [← Complex.exp_log hv]
  rw [show Complex.exp (Complex.log v)/z =
    Complex.exp (Complex.log v-Complex.log z) by rw [Complex.exp_sub,Complex.exp_log hz],
    Complex.log_exp h.1 h.2]

theorem small_shift {v : ℂ} (h : ‖v‖ < ‖z‖) (hb : z.re < 0 → ‖v‖ < |z.im|) :
    Complex.log (z+v) - Complex.log z = Complex.log (1+v/z) := by
  have hz := norm_pos_iff.mp ((norm_nonneg v).trans_lt h)
  have hv : z+v ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he,norm_neg] at h
    exact lt_irrefl _ h
  have he : (z+v)/z = 1+v/z := by rw [add_div,div_self hz]
  rcases le_or_gt 0 z.re with hr | hr
  · have hl : ‖v/z‖ < 1 := by rw [norm_div];exact (div_lt_one (norm_pos_iff.mpr hz)).mpr h
    have hp : 0 < (1+v/z).re := by
      rw [Complex.add_re,Complex.one_re]
      linarith only [hl,(abs_le.mp (Complex.abs_re_le_norm (v/z))).1]
    have hn : 1+v/z ≠ 0 := by intro a;rw [a,Complex.zero_re] at hp;exact lt_irrefl _ hp
    have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
    have hc := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hr)
    have hlog := Complex.log_mul hn hz
      ⟨by linarith only [ha.1,hc.1],by linarith only [ha.2,hc.2]⟩
    rw [← he,div_mul_cancel₀ _ hz,he] at hlog
    exact sub_eq_iff_eq_add.mpr hlog
  rw [← he]
  refine log_ratio hz hv ?_
  have hh := (Complex.abs_im_le_norm v).trans_lt (hb hr)
  rcases lt_or_ge z.im 0 with hn | hn
  · rw [abs_of_neg hn] at hh
    have ha : (z+v).arg < 0 := Complex.arg_neg_iff.mpr (by
      rw [Complex.add_im]; linarith only [(abs_lt.mp hh).2])
    have hc := Complex.arg_neg_iff.mpr hn
    exact ⟨by linarith only [hc,Complex.neg_pi_lt_arg (z+v)],
      by linarith only [ha,Complex.neg_pi_lt_arg z]⟩
  rw [abs_of_nonneg hn] at hh
  have ha : 0 ≤ (z+v).arg := Complex.arg_nonneg_iff.mpr (by
    rw [Complex.add_im];linarith only [(abs_lt.mp hh).1])
  have hc := Complex.arg_nonneg_iff.mpr hn
  have ha' : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr
    (Or.inr ((abs_nonneg _).trans_lt hh).ne')
  exact ⟨by linarith only [ha,ha'],by linarith only [hc,Complex.arg_le_pi (z+v)]⟩

end
end VortexM2.BoundaryLog
