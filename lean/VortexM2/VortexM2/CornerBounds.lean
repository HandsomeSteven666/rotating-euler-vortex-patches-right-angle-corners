import VortexM2.ScalarTwo
import VortexM2.ArcBounds

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

def stop : ℝ := (2:ℝ)^(-64:ℤ)
abbrev Zone := Ioc (0:ℝ) stop

theorem small (hd : d ∈ Zone) : d ≤ 1/1000000 :=
  hd.2.trans (by norm_num [stop])

theorem inner (hd : d ∈ Zone) : d ∈ Arc.Inner :=
  ⟨hd.1,by linarith [small hd]⟩

theorem log_d (hd : d ∈ Zone) : Real.log d ≤ -44 := by
  have h := Real.log_le_log hd.1 hd.2
  rw [stop,Real.log_zpow] at h
  push_cast at h
  linarith only [h,Real.log_two_gt_d9]

theorem credit (hd : d ∈ Zone) : 46 ≤ endpointWeight d := by
  have h := (Real.le_log_iff_exp_le Real.pi_pos).mpr
    (Wall.exp_one.trans (by linarith [Real.pi_gt_three] : (68:ℝ)/25 ≤ Real.pi))
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hd.1.ne']
  linarith only [log_d hd,h]

theorem size (hs : s ∈ Ioc 0 Real.pi) : 0 ≤ old s ∧ old s ≤ 2*s ∧ old s ≤ 16/5 :=
  oldCenter_wide_cone hs

theorem value (hs : s ∈ Ioc 0 Real.pi) :
    old s = centerA s * (1-centerZ s*centerPolynomial oldCoefficients (centerZ s)) :=
  clampedCandidate_matches _ (⟨s,hs.1.le,hs.2⟩ : PhaseInterval)

theorem low (hs : s ∈ Ioc 0 Real.pi) : centerA s ≤ old s := by
  obtain ⟨hz,h1⟩ := centerZ_range hs.1 hs.2
  have he := (centerPolynomial_le_majorant oldCoefficients hz.le h1).trans
    (show (coeffMajorant oldCoefficients:ℝ) ≤ 0 by exact_mod_cast oldCoeff_neg.le)
  have ha : 0 ≤ centerA s := (half_pos hs.1).le.trans (Wall.qrange ⟨hs.1.le,hs.2⟩).1
  rw [value hs]
  exact le_mul_of_one_le_right ha (by linarith only [mul_nonpos_of_nonneg_of_nonpos hz.le he])

theorem short (hs : s ∈ Ioc 0 (1/100)) : 99/100*s ≤ old s :=
  (Wall.qfrac hs.1.le (by linarith [hs.2,Real.pi_gt_three])).trans
    (low ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩)

theorem abs_sum : (oldCoefficients.map abs).sum ≤ 3 := by
  let h := (-14790313680995317/10000000000000000:ℚ)
  have he : oldCoefficients = h :: oldCoefficients.tail := rfl
  have hh : h + (oldCoefficients.tail.map abs).sum < 0 := oldCoeff_neg
  rw [he,List.map_cons,List.sum_cons,abs_of_neg (show h < 0 by norm_num [h])]
  have ht : (oldCoefficients.tail.map abs).sum ≤ -h := by
    rw [← zero_sub,le_sub_iff_add_le,add_comm]
    exact hh.le
  exact (add_le_add (le_refl (-h)) ht).trans (by norm_num [h])

theorem target (hd : d ∈ Zone) : 99/100*d ≤ old d ∧ old d ≤ 107/100*d := by
  have h := Arc.phase (inner hd)
  have hz : centerZ d ∈ Icc 0 (1/45) := by
    have ha := (Wall.arg h).2.trans (by linarith [hd.1] : (2:ℝ)/3*d ≤ d)
    have hb := (Real.log_le_log (Wall.arg h).1 ha).trans (log_d hd)
    refine ⟨(centerZ_range hd.1 h.2).1.le,?_⟩
    rw [centerZ,if_neg hd.1.ne',← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp := weighted_abs_tail oldCoefficients 0 hz.1 (show centerZ d ≤ 1 by linarith [hz.2])
  rw [QPoly.eval_weightedCheb] at hp
  simp only [zero_add,centerPolynomial] at hp
  have hu : |centerPolynomial oldCoefficients (centerZ d)| ≤ 3 :=
    hp.trans (by exact_mod_cast abs_sum)
  have he : 1-centerZ d*centerPolynomial oldCoefficients (centerZ d) ≤ 107/100 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hz.1,hz.2]
  have ha := Wall.qrange ⟨hd.1.le,h.2⟩
  refine ⟨short ⟨hd.1,by linarith [small hd]⟩,?_⟩
  rw [value h]
  linarith only [mul_le_mul_of_nonneg_left he ((half_pos hd.1).le.trans ha.1),ha.2]

end
end VortexM2.Corner
