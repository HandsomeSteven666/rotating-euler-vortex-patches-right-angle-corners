import VortexM2.TailCombined
import VortexM2.LimitRanges

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

abbrev cut : ℝ := (2:ℝ)^(-64:ℤ)
abbrev error : ℝ := 1/10^27

theorem tiny (hd : 0 < d) (hl : 128 ≤ endpointWeight d) :
    d ≤ (2:ℝ)^(-176:ℤ) := by
  rw [← Real.log_le_log_iff hd (by positivity),Real.log_zpow]
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hd.ne'] at hl
  push_cast
  linarith only [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four,hl,Real.log_two_lt_d9]

theorem fixed {G : ℝ → ℝ} {Y : ℝ} (hm : m = 2 ∨ m = 3) (hG : Measurable G)
    (hc : Cap G Y 5) (hd : d ∈ Ioc 0 Real.pi) (hl : 128 ≤ endpointWeight d) :
    |Pivot.total m G d - mainPart m G d cut| ≤ error := by
  have he := tiny hd.1 hl
  have h : cut ∈ Ioc 0 Real.pi := ⟨by unfold cut;positivity,
    le_trans (by norm_num [cut] : cut ≤ 1) (by linarith [Real.pi_gt_three])⟩
  have hx : 64*d ≤ cut := (mul_le_mul_of_nonneg_left he (by norm_num)).trans (by norm_num [cut])
  exact (main_error hm hd hG hc h hx).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he h.1.le) (by norm_num)).trans
      (by norm_num [cut,error]))

def Trace (m : ℕ) (G : ℝ → ℝ) (ε M : ℝ) : Prop :=
  Limit.Trace 7 m G ε ∧ ∀ L ∈ Icc 128 M,
    |mainPart m G (Limit.angle L) cut| + error ≤ ε*(4*Real.pi*L)

theorem trace {G : ℝ → ℝ} {Y ε M : ℝ} (hm : m = 2 ∨ m = 3) (hG : Measurable G)
    (hc : Cap G Y 5) (h : Trace m G ε M)
    (hh : ∀ d ∈ Ioc 0 Real.pi, M ≤ endpointWeight d → |Low.traceF m G d| ≤ ε) :
    ∀ d ∈ Ioc 0 Real.pi, |Low.traceF m G d| ≤ ε := by
  intro d hd
  rcases le_total M (endpointWeight d) with hl|hl
  · exact hh d hd hl
  have hp := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  rw [Pivot.trace_eq hm hG hc hd,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*endpointWeight d),
    div_le_iff₀ (by positivity)]
  rcases le_total (endpointWeight d) 128 with hx|hx
  · exact Limit.extend_trace (by decide) h.1 hd (hx.trans (by norm_num))
  have he := h.2 _ ⟨hx,hl⟩
  rw [Limit.at_weight hd.1] at he
  have ha := (abs_sub_abs_le_abs_sub (Pivot.total m G d) (mainPart m G d cut)).trans
    (fixed hm hG hc hd hx)
  linarith only [ha,he]

end
end VortexM2.Tail
