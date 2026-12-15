import VortexM2.LimitEstimate

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem budget_int (h : Zone d) :
    IntervalIntegrable (budget d) volume (4*d) Real.pi ∧
    (∫ s in (4*d)..Real.pi, budget d s) ≤ 3700*d^2 := by
  have hd := h.phase.1
  have hl := h.pos
  have hp : 0 < 4*d := by positivity
  obtain ⟨hi,he⟩ := column_integral d (1500/endpointWeight d) 7500 hd.le
    (by norm_num) hp Real.pi_pos
  have hc : IntervalIntegrable (fun _ : ℝ => 56*d^2) volume (4*d) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have ha : Real.log (Real.pi/(4*d)) ≤ endpointWeight d := by
    refine (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hd
      (by linarith : d ≤ 4*d))).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  have hb : 1500/endpointWeight d*d^2*Real.log (Real.pi/(4*d)) ≤ 1500*d^2 :=
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1500/endpointWeight d*d^2)).trans_eq
      (by field_simp)
  have hh : 7500*d^3*(4*d)⁻¹ = 1875*d^2 := by field_simp; ring
  have q : budget d = fun s => column d (1500/endpointWeight d) 7500 s + 56*d^2 := by
    funext s
    rw [budget,column]
    ring
  rw [q]
  refine ⟨hi.add hc,?_⟩
  rw [intervalIntegral.integral_add hi hc,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [he,hb,hh,mul_le_mul_of_nonneg_left Real.pi_lt_four.le (sq_nonneg d),
    pow_pos hd 3,sq_nonneg d]

end
end VortexM2.Limit
