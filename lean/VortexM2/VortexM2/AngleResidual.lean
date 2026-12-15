import VortexM2.AngleIntegral
import VortexM2.ArcBounds

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

open Low
variable {c : List ℚ}

theorem graph_mono (hc : Arc.Shape c) : Monotone (graph c 0) := by
  have h (s : ℝ) : graph c 0 s = graph c 0 (clampPhase s) := by
    change clampedCandidate c s + s*(0:E).1 (clampPhase s) =
      clampedCandidate c (clampPhase s) + (clampPhase s:ℝ)*(0:E).1 (clampPhase (clampPhase s))
    rw [clampedCandidate_matches c (clampPhase s)]
    simp [clampedCandidate]
  intro a b hab
  rw [h a,h b]
  have he : (clampPhase a:ℝ) ≤ clampPhase b := max_le_max le_rfl (min_le_min le_rfl hab)
  linarith only [(Arc.increase hc (clampPhase a).2 (clampPhase b).2 he).1,
    Wall.qmono (clampPhase a).2 (clampPhase b).2 he]

def oneDim (n m : ℕ) (c : List ℚ) (d : ℝ) :=
  reduced n m (graph c 0) (9/5) d (graph c 0 d) / den d

theorem trace_error (n m : ℕ) (hc : Arc.Shape c) (hd : d ∈ Ioc 0 Real.pi) :
    |traceF m (graph c 0) d - oneDim n m c d| ≤ 18/5*(1/3:ℝ)^n / den d := by
  have hp : Cap (graph c 0) (9/5) 2 := by
    intro s hs
    obtain ⟨a,b,_,e⟩ := Arc.box hc hs
    exact ⟨a,b,by linarith [hs.1]⟩
  have h := Arc.box hc hd
  have he := (reduction n m (graph_mono hc) hp ⟨by norm_num,le_rfl⟩
    ⟨hd.1.le,hd.2⟩ ⟨h.1,h.2.1⟩).2
  rw [traceF,oneDim,← sub_div,abs_div,abs_of_pos (den_pos hd)]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (den_pos hd).le

theorem trace_fixed (m : ℕ) (hc : Arc.Shape c) (hd : d ∈ Icc (1/100000) Real.pi) :
    |traceF m (graph c 0) d - oneDim 48 m c d| ≤ 1/10^12 := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  refine (trace_error 48 m hc ⟨hp,hd.2⟩).trans ?_
  rw [div_le_iff₀ (den_pos ⟨hp,hd.2⟩),den,endpointWeight]
  have hl := Real.log_nonneg ((one_le_div hp).mpr hd.2)
  linarith only [mul_nonneg (sq_nonneg d) hl,pow_le_pow_left₀ (by norm_num) hd.1 2]

#print axioms trace_fixed

end
end VortexM2.Angle
