import VortexM2.BoundaryLogClearance

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem Clear.shift (h : Clear a z) (ha : 0 < a) (hv : ‖v‖ ≤ a/2) :
    ‖Complex.log (z+v)-Complex.log z‖ ≤ 2*‖v‖/a := by
  have hr : ‖v‖ < a := by linarith only [ha,hv]
  have hb : z.re < 0 → ‖v‖ < |z.im| := by
    intro ht
    have he := h (-z.re) (neg_nonneg.mpr ht.le)
    have hc : ‖z+((-z.re:ℝ):ℂ)‖ ≤ |z.im| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,sq_abs]
      exact le_of_eq (by ring)
    exact hr.trans_le (he.trans hc)
  have hl : ‖v/z‖ ≤ ‖v‖/a := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ha h.norm_le
  have hh := hl.trans ((div_le_iff₀ ha).mpr (by linarith only [hv] : ‖v‖ ≤ 1/2*a))
  rw [small_shift (hr.trans_le h.norm_le) hb,mul_div_assoc]
  exact (log_twice hh).trans (mul_le_mul_of_nonneg_left hl (by norm_num))

set_option exponentiation.threshold 512 in
theorem band_floor (i : Fin 7) (hx : x ∈ Icc 1 2) :
    (1:ℝ)/2^300 ≤ Limit.angle (2^i.val*x)/2^100 := by
  have hi : (2:ℝ)^i.val ≤ 2^6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hl : (2:ℝ)^i.val*x ≤ 128 := by
    exact (mul_le_mul hi hx.2 (by linarith only [hx.1]) (by positivity)).trans (by norm_num)
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right (angle_floor hl)
    (by norm_num : (0:ℝ) ≤ 2^100))

set_option exponentiation.threshold 512 in
theorem band_accuracy (i : Fin 7) (hx : x ∈ Icc 1 2) (hv : ‖v‖ ≤ 1/2^384)
    (hz : Clear (Limit.angle (2^i.val*x)/2^100) z) :
    ‖Complex.log (z+v)-Complex.log z‖ ≤ 1/2^83 := by
  have hp : (0:ℝ) < 1/2^300 := by positivity
  have h : Clear (1/2^300) z := fun t ht => (band_floor i hx).trans (hz t ht)
  refine (h.shift hp (hv.trans (by norm_num))).trans ?_
  rw [div_le_iff₀ hp]
  linarith only [hv]

end
end VortexM2.BoundaryLog
