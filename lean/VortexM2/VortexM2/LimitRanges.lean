import VortexM2.LimitTails
import VortexM2.Stage39

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def Trace (n m : ℕ) (F : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin n, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    |Pivot.total m F (angle L)| ≤ ε * (4*Real.pi*L)

theorem weight_angle (x : ℝ) : endpointWeight (angle x) = x := by
  rw [endpointWeight,angle,← div_div,div_self Real.pi_pos.ne',one_div,
    Real.log_inv,Real.log_exp]
  ring

theorem angle_ge (i : ℕ) (hu : u ∈ Icc (1:ℝ) 2) : 1 ≤ (2:ℝ)^i*u :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hu.1

theorem from_trace {ε : ℝ} (h : Pivot.Trace m F ε) (n : ℕ) : Trace n m F ε := by
  intro i u hu
  have he := h _ (angle_phase (angle_ge i.val hu))
  rw [weight_angle] at he
  exact he

theorem extend_trace {n : ℕ} {ε : ℝ} (hn : 0 < n) (h : Trace n m F ε)
    (hd : d ∈ Ioc 0 Real.pi) (hl : endpointWeight d ≤ 2^n) :
    |Pivot.total m F d| ≤ ε * (4*Real.pi*endpointWeight d) := by
  have hu := endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1
  obtain ⟨i,u,hx,he⟩ := dyadic n ⟨hu,hl⟩ hn
  have hr : |Pivot.total m F (angle (2^i.val*u))| ≤ ε * (4*Real.pi*(2^i.val*u)) := h i u hx
  rwa [← he,at_weight hd.1] at hr

theorem trace2 : Trace 54 2 initialNewtonProfile residualCap ↔ Dozen.Trace := by
  refine ⟨?_,fun ht => from_trace (Pivot.trace2.mpr ht) _⟩
  intro h d hd
  rcases le_total (10^16) (endpointWeight d) with hl|hl
  · exact small2 hd hl
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  have hc : Cap initialNewtonProfile (5*Real.pi) 5 :=
    fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  have hp := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  rw [Pivot.trace_eq (Or.inl rfl) g.continuous.measurable hc hd,abs_div,
    abs_of_pos (by positivity : 0 < 4*Real.pi*endpointWeight d),div_le_iff₀ (by positivity)]
  exact extend_trace (by decide) h hd (hl.trans (by norm_num))

theorem trace3 : Trace 44 3 Solo.F (24/100000000000) ↔ Ridge.Trace3 := by
  refine ⟨?_,fun ht => from_trace (Pivot.trace3.mpr ht) _⟩
  intro h d hd
  rcases le_total (10^13) (endpointWeight d) with hl|hl
  · exact small3 hd hl
  have hp := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  rw [Pivot.trace_eq (Or.inr rfl) Ridge.data3.meas Solo.cap_F hd,abs_div,
    abs_of_pos (by positivity : 0 < 4*Real.pi*endpointWeight d),div_le_iff₀ (by positivity)]
  exact extend_trace (by decide) h hd (hl.trans (by norm_num))

end
end VortexM2.Limit
