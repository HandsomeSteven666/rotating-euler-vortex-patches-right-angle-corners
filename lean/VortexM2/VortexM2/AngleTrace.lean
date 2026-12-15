import VortexM2.AngleResidual

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

open Low
variable {c : List ℚ} {Y : ℝ}

def Trace (m : ℕ) (c : List ℚ) (Y : ℝ) : Prop :=
  ∀ d ∈ Ioc 0 Real.pi, |traceF m (graph c 0) d| ≤ Y ∨
    ∃ n, |oneDim n m c d| + 18/5*(1/3:ℝ)^n / den d ≤ Y

theorem Trace.full (h : Trace m c Y) (hc : Arc.Shape c) :
    ∀ d ∈ Ioc 0 Real.pi, |traceF m (graph c 0) d| ≤ Y := by
  intro d hd
  rcases h d hd with h|⟨n,h⟩
  · exact h
  linarith only [h,trace_error n m hc hd,
    abs_sub_abs_le_abs_sub (traceF m (graph c 0) d) (oneDim n m c d)]

theorem Trace.fixed (hc : Arc.Shape c)
    (inner : ∀ d ∈ Ioc 0 (1/100000), |traceF m (graph c 0) d| ≤ Y)
    (outer : ∀ d ∈ Icc (1/100000) Real.pi, |oneDim 48 m c d| ≤ Y - 1/10^12) :
    Trace m c Y := by
  intro d hd
  left
  rcases le_or_gt d (1/100000) with h|h
  · exact inner d ⟨hd.1,h⟩
  have hh : d ∈ Icc (1/100000) Real.pi := ⟨h.le,hd.2⟩
  linarith only [outer d hh,trace_fixed m hc hh,
    abs_sub_abs_le_abs_sub (traceF m (graph c 0) d) (oneDim 48 m c d)]

#print axioms Trace.full
#print axioms Trace.fixed

end
end VortexM2.Angle
