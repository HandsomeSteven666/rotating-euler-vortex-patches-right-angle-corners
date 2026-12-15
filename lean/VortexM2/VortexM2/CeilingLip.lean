import VortexM2.CeilingSlope

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem derivative (hs : s ∈ Ioc 0 (1/50)) :
    ∃ a ∈ Icc (0:ℝ) (156/100), HasDerivAt old a s := by
  have hx : s ∈ Ioo 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  have h := candidateProfile_deriv_of_polynomial hx.1 hx.2.le
    (centerPolynomial_hasDerivAt oldCoefficients (centerZ s))
  rw [← (centerPolynomial_hasDerivAt oldCoefficients (centerZ s)).deriv,← monoExpr_eq] at h
  have hl := slope_range ⟨(centerZ_range hx.1 hx.2.le).1,centerZ_lt_one_interior hx.1 hx.2⟩ (z5 hs)
  have hr : 0 ≤ 1-s/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hx.2.le)
  refine ⟨(1-s/Real.pi)*monoExpr oldCoefficients (centerZ s),
    ⟨mul_nonneg hr hl.1,(mul_le_of_le_one_left hl.1
      (sub_le_self _ (div_nonneg hx.1.le Real.pi_pos.le))).trans hl.2⟩,?_⟩
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  exact clampedCandidate_matches _ (⟨z,hz.1.le,hz.2.le⟩ : PhaseInterval)

theorem span (ha : 0 < a) (hb : b ≤ 1/50) (h : a ≤ b) :
    |old b-old a| ≤ 156/100*|b-a| := by
  have he (x : ℝ) (hx : x ∈ Icc a b) := derivative (s := x) ⟨ha.trans_le hx.1,hx.2.trans hb⟩
  have h1 := Edge.growth (f := fun _ => (0:ℝ)) (g := old) h (by
    intro x hx
    obtain ⟨_,hl,hd⟩ := he x hx
    exact ⟨_,_,hasDerivAt_const x 0,hd,hl.1⟩)
  have h2 := Edge.growth (f := old) (g := fun x => 156/100*x) h (by
    intro x hx
    obtain ⟨_,hl,hd⟩ := he x hx
    exact ⟨_,_,hd,(hasDerivAt_id' x).const_mul _,by simpa only [mul_one] using hl.2⟩)
  rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ old b-old a),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h2]

theorem local_lip (hd : d ∈ Zone) (hs : s ∈ Ioc 0 (2*d)) :
    |old d-old s| ≤ 156/100*|s-d| := by
  rcases le_total s d with h|h
  · rw [abs_sub_comm s d]
    exact span hs.1 (by linarith [hd.2]) h
  rw [abs_sub_comm (old d)]
  exact span hd.1 (by linarith [hd.2,hs.2]) h

end
end VortexM2.Ceiling
