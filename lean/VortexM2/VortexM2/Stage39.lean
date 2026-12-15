import VortexM2.Stage38
import VortexM2.PivotTrace
import VortexM2.PivotMix

open Set MeasureTheory
namespace VortexM2
namespace Pivot
noncomputable section

def Trace (m : ℕ) (F : ℝ → ℝ) (ε : ℝ) := ∀ d ∈ Ioc 0 Real.pi,
  |total m F d| ≤ ε * (4*Real.pi*endpointWeight d)

def Tests (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (z : ℝ) := ∀ d ∈ Span.outer,
  ∃ r p a b, Check m F (C d) d z r p a b

theorem trace_iff {m : ℕ} {F : ℝ → ℝ} {a b ε : ℝ}
    (hm : m = 2 ∨ m = 3) (hf : Measurable F) (hc : Sector.Cap F a b) :
    Trace m F ε ↔ ∀ d ∈ Ioc 0 Real.pi, |Low.traceF m F d| ≤ ε := by
  unfold Trace
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  have he : 0 < endpointWeight d := zero_lt_one.trans_le
    (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  rw [trace_eq hm hf hc hd,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*endpointWeight d),
    div_le_iff₀ (by positivity)]

theorem trace2 : Trace 2 initialNewtonProfile residualCap ↔ Dozen.Trace := by
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  have h : Sector.Cap initialNewtonProfile (5*Real.pi) 5 :=
    fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  exact trace_iff (Or.inl rfl) g.continuous.measurable h

theorem trace3 : Trace 3 Solo.F (24/100000000000) ↔ Ridge.Trace3 :=
  trace_iff (Or.inr rfl) Ridge.data3.meas Solo.cap_F

theorem two (h : Tests 2 Scalar.old mix2 (423/500)) : Span.Tests2 := by
  intro d hd
  obtain ⟨r,p,a,b,he⟩ := h d hd
  exact ⟨r,p,_,_,to_bounds (Or.inl rfl) (Span.outer_phase hd) (mix2_eq d) he⟩

theorem three (h : Tests 3 Solo.F mix3 (21/25)) : Span.Tests3 := by
  intro d hd
  obtain ⟨r,p,a,b,he⟩ := h d hd
  exact ⟨r,p,_,_,to_bounds (Or.inr rfl) (Span.outer_phase hd) (mix3_eq d) he⟩

end
end Pivot

theorem strict_all_of_pivot (hr : Pivot.Trace 2 initialNewtonProfile residualCap)
    (hb : Pivot.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Pivot.Trace 3 Solo.F (24/100000000000))
    (hz : Pivot.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_span_tests (Pivot.trace2.mp hr) (Pivot.two hb)
    (Pivot.trace3.mp ht) (Pivot.three hz) m hm

#check strict_ge_four
#check strict_all_of_pivot
#check Pivot.log_id
#check Pivot.rem_mono
#check Pivot.error_bound
#check Pivot.wave_eq
#check Pivot.scaled_eq
#check Pivot.trace_eq
#check Pivot.rows
#check Pivot.approx_eq
#check Pivot.trace2
#check Pivot.trace3
#print Pivot.Check
#print Pivot.Tests
#print Pivot.Trace
#print axioms Pivot.scaled_eq
#print axioms Pivot.trace_eq
#print axioms Pivot.to_bounds
#print axioms Pivot.approx_eq
#print axioms strict_all_of_pivot
#print axioms strict_ge_four

end VortexM2
