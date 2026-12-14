import VortexM2.ArcShape
import VortexM2.WallEnd
import VortexM2.TipIntegrals
import VortexM2.MotionTube

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem value (c : List ℚ) (hs : s ∈ Icc 0 Real.pi) :
    graph c 0 s = centerA s * (1-centerZ s*centerPolynomial c (centerZ s)) := by
  change clampedCandidate c s + s*(0:E).1 (clampPhase s) = _
  rw [show clampedCandidate c s = candidateProfile c s from
    clampedCandidate_matches c (⟨s,hs⟩ : PhaseInterval),candidateProfile]
  simp

theorem span (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    925/1000 * centerA s ≤ graph c 0 s ∧ graph c 0 s ≤ 1131/1000 * centerA s := by
  have h : s ∈ Icc 0 Real.pi := ⟨hs.1.le,hs.2⟩
  have ha := (half_pos hs.1).le.trans (Wall.qrange h).1
  obtain ⟨hl,hu⟩ := hc.range _ (Wall.zrange h)
  rw [value _ h,mul_comm (centerA s)]
  exact ⟨mul_le_mul_of_nonneg_right hl ha,mul_le_mul_of_nonneg_right hu ha⟩

theorem short (hc : Shape c) (hs : s ∈ Ioc 0 (1/100)) :
    998/1000*s ≤ graph c 0 s := by
  have hx : s ∈ Ioc 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  have hz := Wall.z6 hx hs.2
  have h := hc.tip _ (show centerZ s ∈ Icc 0 (1/3) from ⟨hz.1,by linarith [hz.2]⟩)
  have ha := Wall.qfrac hs.1.le (r := 9982/10000) (by linarith [Real.pi_gt_three,hs.2])
  rw [value c ⟨hs.1.le,hx.2⟩]
  linarith only [mul_le_mul ha h (by norm_num) (by linarith [hs.1]),hs.1]

theorem actual_deriv (c : List ℚ) (hd : d ∈ Ioo 0 Real.pi) :
    HasDerivAt (graph c 0) ((1-d/Real.pi)*monoExpr c (centerZ d)) d := by
  have h := candidateProfile_deriv_of_polynomial hd.1 hd.2.le
    (centerPolynomial_hasDerivAt c (centerZ d))
  rw [← (centerPolynomial_hasDerivAt c (centerZ d)).deriv,← monoExpr_eq] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hd] with s hs
  exact value c ⟨hs.1.le,hs.2.le⟩

theorem increase (hc : Shape c) (hs : s ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi)
    (hsd : s ≤ d) :
    779/1000*(centerA d-centerA s) ≤ graph c 0 d - graph c 0 s ∧
    graph c 0 d - graph c 0 s ≤ 1172/1000*(centerA d-centerA s) := by
  have ac : Continuous centerA := continuous_iff_continuousAt.mpr fun x => (centerA_deriv x).continuousAt
  have gc := (profile hc.small mem).cont
  have hh (x : ℝ) (hx : x ∈ interior (Icc 0 Real.pi)) :
      HasDerivAt (graph c 0) ((1-x/Real.pi)*monoExpr c (centerZ x)) x ∧
      0 ≤ 1-x/Real.pi ∧ monoExpr c (centerZ x) ∈ Icc (779/1000) (1172/1000) := by
    rw [interior_Icc] at hx
    exact ⟨actual_deriv c hx,sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hx.2.le),
      hc.deriv _ ⟨(centerZ_range hx.1 hx.2.le).1,centerZ_lt_one_interior hx.1 hx.2⟩⟩
  constructor
  · have h : MonotoneOn (fun x => graph c 0 x-779/1000*centerA x) (Icc 0 Real.pi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (gc.sub (continuous_const.mul ac)).continuousOn
      · exact fun x hx => ((hh x hx).1.sub ((centerA_deriv x).const_mul _)).differentiableAt.differentiableWithinAt
      intro x hx
      obtain ⟨hf,ha,he⟩ := hh x hx
      rw [(hf.sub ((centerA_deriv x).const_mul (779/1000))).deriv]
      linarith only [mul_le_mul_of_nonneg_left he.1 ha]
    linarith only [h hs hd hsd]
  have h : MonotoneOn (fun x => 1172/1000*centerA x-graph c 0 x) (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_const.mul ac).sub gc).continuousOn
    · exact fun x hx => (((centerA_deriv x).const_mul _).sub (hh x hx).1).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨hf,ha,he⟩ := hh x hx
    rw [(((centerA_deriv x).const_mul (1172/1000)).sub hf).deriv]
    linarith only [mul_le_mul_of_nonneg_left he.2 ha]
  linarith only [h hs hd hsd]

#print axioms increase

end
end VortexM2.Arc
