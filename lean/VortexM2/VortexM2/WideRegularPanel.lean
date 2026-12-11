import VortexM2.WideTraceGauss
import VortexM2.RatObservationBand

open Set Finset MeasureTheory
namespace VortexM2

noncomputable def wideBoundary (k : ℕ) : ℝ := 1+(k:ℝ)/1024
noncomputable def wideMidpoint (k : ℕ) : ℝ := 1+((k:ℝ)+1/2)/1024

noncomputable def regularTraceAtL (L : ℝ) : ℝ→ℝ :=
  let d:=Real.pi*Real.exp (1-L)
  realRegTrace d (initialNewtonProfile d) (deriv initialNewtonProfile d)

noncomputable def wideCellGauss (L : ℝ) (k : ℕ) : ℝ :=
  (1/1024:ℝ)*(∑ i : Fin 32,gauss32Weight i*
    regularTraceAtL L (wideMidpoint k+(1/2048:ℝ)*(2*gauss32Node i-1)))

noncomputable def wideRegularGauss (L : ℝ) : ℝ :=
  (Finset.range 1024).sum (wideCellGauss L)

theorem wideCellGauss_error {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5))
    {k : ℕ} (hk : k<1024) :
    |(∫ s in wideBoundary k..wideBoundary (k+1), regularTraceAtL L s)-wideCellGauss L k|≤
      (1/1024:ℝ)*((8/2^64)*150000) := by
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
  have hk1 : (k:ℝ)≤1023 := by exact_mod_cast Nat.le_of_lt_succ hk
  have hm : wideMidpoint k∈Icc (1+1/2048:ℝ) (2-1/2048) := by
    unfold wideMidpoint
    exact ⟨by linarith,by linarith⟩
  have H := firstRegularTrace_gauss_wide hL hm
  dsimp at H
  have h1 : wideMidpoint k-1/2048=wideBoundary k := by unfold wideMidpoint wideBoundary; ring
  have h2 : wideMidpoint k+1/2048=wideBoundary (k+1) := by unfold wideMidpoint wideBoundary; push_cast; ring
  rw [h1,h2,show (2:ℝ)*(1/2048)=1/1024 by norm_num] at H
  exact H

theorem wideRegularGauss_error {L : ℝ} (hL : L∈Ioc (1:ℝ) (6/5)) :
    |(∫ s in (1:ℝ)..(2:ℝ), regularTraceAtL L s)-wideRegularGauss L|≤7/10^14 := by
  have hd := firstObservation_d_range (show L∈Icc (1:ℝ) (6/5) from ⟨hL.1.le,hL.2⟩)
  have hc : ContinuousOn (regularTraceAtL L) (Icc (1:ℝ) 2) :=
    regularTrace_continuousOn hd _ _
  have hi (k : ℕ) (hk : k<1024) :
      IntervalIntegrable (regularTraceAtL L) volume (wideBoundary k) (wideBoundary (k+1)) := by
    have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
    have hk1 : (k:ℝ)≤1023 := by exact_mod_cast Nat.le_of_lt_succ hk
    have hm : wideBoundary k≤wideBoundary (k+1) := by unfold wideBoundary; push_cast; linarith
    apply ContinuousOn.intervalIntegrable_of_Icc hm
    apply hc.mono
    intro s hs
    have hl := hs.1
    have hh := hs.2
    unfold wideBoundary at hl hh
    push_cast at hh
    exact ⟨by linarith,by linarith⟩
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  have hf : wideBoundary 0=1 := by norm_num [wideBoundary]
  have hg : wideBoundary 1024=2 := by norm_num [wideBoundary]
  rw [hf,hg] at he
  rw [←he,wideRegularGauss,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈Finset.range 1024, (1/1024:ℝ)*((8/2^64)*150000) :=
      Finset.sum_le_sum fun i hi => wideCellGauss_error hL (Finset.mem_range.mp hi)
    _ ≤ _ := by norm_num [Finset.sum_const]

#print axioms wideRegularGauss_error
end VortexM2
