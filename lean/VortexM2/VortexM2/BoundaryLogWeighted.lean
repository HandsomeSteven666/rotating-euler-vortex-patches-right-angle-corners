import VortexM2.BoundaryLogLogSafety

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem Clear.weighted (h : Clear a z) (ha : 0 < a) (hv : ‖v-z‖ ≤ a/2) :
    ‖z‖ * ‖Complex.log v - Complex.log z‖ ≤ 2 * ‖v-z‖ := by
  have hr : ‖v-z‖ < a := by linarith only [ha,hv]
  have hp := ha.trans_le h.norm_le
  have hb : z.re < 0 → ‖v-z‖ < |z.im| := by
    intro ht
    have he := h (-z.re) (neg_nonneg.mpr ht.le)
    have hc : ‖z+((-z.re:ℝ):ℂ)‖ ≤ |z.im| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,sq_abs]
      exact le_of_eq (by ring)
    exact hr.trans_le (he.trans hc)
  have hh : ‖(v-z)/z‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ hp]
    linarith only [hv,h.norm_le]
  have he := small_shift (hr.trans_le h.norm_le) hb
  rw [add_sub_cancel] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (log_twice hh) hp.le).trans_eq ?_
  rw [norm_div]
  field_simp

def unitError : ℝ := 1/2^384

theorem unit_pos : 0 < unitError := by unfold unitError;positivity

def LogApprox (J : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, Clear (1/2^300) z → ‖z‖ ≤ 2 → ‖z‖ * ‖J z-Complex.log z‖ ≤ 4*unitError

set_option exponentiation.threshold 512 in
theorem approx_of_round {J : ℂ → ℂ}
    (hj : ∀ z : ℂ, Clear (1/2^300) z → ‖z‖ ≤ 2 →
      ∃ v : ℂ, ‖v-z‖ ≤ unitError ∧ ‖J z-Complex.log v‖ ≤ unitError) :
    LogApprox J := by
  intro z hz h
  obtain ⟨v,hv,he⟩ := hj z hz h
  have ha := hz.weighted (by positivity) (hv.trans (by unfold unitError;norm_num))
  have hb := mul_le_mul h he (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (J z)
    (Complex.log v) (Complex.log z)) (norm_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [hb,ha,hv]

end
end VortexM2.BoundaryLog
