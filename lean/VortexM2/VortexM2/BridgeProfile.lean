import VortexM2.TailFixed

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

structure Frame (P G : ℝ → ℝ) (Y : ℝ) : Prop where
  cont : Continuous P
  bound : ∀ z ∈ Icc (0:ℝ) 1, |P z| ≤ 3
  graph : ∀ s ∈ Ioc 0 Real.pi, G s = centerA s * mellinQ P (centerZ s)
  meas : Measurable G
  cap : Cap G Y 5

theorem poly (h : (c.map abs).sum ≤ 3) (hz : z ∈ Icc (0:ℝ) 1) :
    |centerPolynomial c z| ≤ 3 := by
  have he := weighted_abs_tail c 0 hz.1 hz.2
  rw [QPoly.eval_weightedCheb] at he
  simp only [zero_add,centerPolynomial] at he
  exact he.trans (by exact_mod_cast h)

abbrev P2 := centerPolynomial newCoefficients
abbrev P3 := centerPolynomial Low.c3

theorem frame2 : Frame P2 initialNewtonProfile (5*Real.pi) := by
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  refine ⟨centerPolynomial_continuous _,fun _ hz => poly newCoefficient_sum_le_three hz,
    ?_,g.continuous.measurable,fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩⟩
  intro s hs
  change clampedCandidate newCoefficients s + s * (0:WeightedBanach).1 (clampPhase s) =
    candidateProfile newCoefficients s
  simpa using clampedCandidate_matches newCoefficients (⟨s,Ioc_subset_Icc_self hs⟩ : PhaseInterval)

theorem frame3 : Frame P3 Solo.F (2*Real.pi) := by
  refine ⟨centerPolynomial_continuous _,fun _ hz => poly (Low.c3_sum.trans (by norm_num)) hz,
    ?_,Solo.profile_F.cont.measurable,Solo.cap_F⟩
  intro s hs
  exact Arc.value Low.c3 (Ioc_subset_Icc_self hs)

theorem zmem (hs : s ∈ Ioc 0 Real.pi) : centerZ s ∈ Icc 0 1 :=
  ⟨(centerZ_range hs.1 hs.2).1.le,(centerZ_range hs.1 hs.2).2⟩

theorem Frame.q (h : Frame P G Y) (hz : z ∈ Icc (0:ℝ) 1) : |mellinQ P z| ≤ 4 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_mul,abs_of_nonneg hz.1]
  linarith only [mul_le_mul hz.2 (h.bound _ hz) (abs_nonneg _) zero_le_one]

theorem Frame.ratio (h : Frame P G Y) (hs : s ∈ Ioc 0 Real.pi) :
    |G s/s - mellinQ P (centerZ s)| ≤ s := by
  have hp := hs.1
  have he : G s/s - mellinQ P (centerZ s) = -(s/(2*Real.pi))*mellinQ P (centerZ s) := by
    rw [h.graph _ hs,centerA]
    field_simp
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.q (zmem hs)) (by positivity : 0 ≤ s/(2*Real.pi))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hp.le,hp]

end
end VortexM2.Bridge
