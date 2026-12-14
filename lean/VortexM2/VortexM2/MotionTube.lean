import VortexM2.Center34Closure
import VortexM2.NearDeltaWIntegral
import VortexM2.NearModulusBounds
import VortexM2.FarBoundaryModulus
import VortexM2.UniformEnvelope
import VortexM2.OffSolutionModulus
import VortexM2.WallEnd

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

/- Uniform bounds for the entire Newton ball. We keep the radius fixed,
so terms Lipschitz in the radius need not pay another logarithm. -/
def budget : ℝ := 1 - Real.log radius34

theorem rp : 0 < radius34 := by norm_num [radius34]
theorem small : radius34 ≤ 1/100 := by norm_num [radius34]

theorem credit : 14 ≤ budget := by
  have he : Real.exp 13 ≤ 10000000 := by
    rw [show (13:ℝ) = (13:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 13).trans (by norm_num)
  have h := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<10000000)).mpr he
  rw [budget,radius34,one_div,Real.log_inv]
  linarith

theorem rate (hm : 2 ≤ m) : 2/(m:ℝ) ∈ Ioc 0 1 := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨div_pos two_pos (by linarith),(div_le_one (by linarith : 0 < (m:ℝ))).mpr hh⟩

theorem size (hx : x ∈ region) : ‖x‖ ≤ radius34 := by
  simpa [region,Metric.mem_closedBall] using hx

theorem displacement (hx : x ∈ region) (hs : s ∈ Ioc 0 Real.pi) (c : List ℚ) :
    |graph c x s - graph c 0 s| ≤ radius34*s := by
  have h := (Low.direction x).bd s hs
  have he : graph c x s - graph c 0 s = sourceDirection x s := by
    change clampedCandidate c s + s*x.1 (clampPhase s) -
      (clampedCandidate c s + s*(0:E).1 (clampPhase s)) = s*x.1 (clampPhase s)
    simp
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_right (size hx) hs.1.le)

theorem center_cap (hc : Small c) (hs : s ∈ Ioc 0 Real.pi) : graph c 0 s ≤ 3 := by
  have hz := centerZ_range hs.1 hs.2
  have h := weighted_abs_tail c 0 hz.1.le hz.2
  rw [QPoly.eval_weightedCheb] at h
  simp only [zero_add,centerPolynomial] at h
  have hp : |centerPolynomial c (centerZ s)| ≤ 3/5 :=
    h.trans ((show ((c.map abs).sum:ℝ) ≤ ((3/5:ℚ):ℝ) from
      Rat.cast_le.mpr hc).trans (by norm_num))
  have hu : |centerZ s * centerPolynomial c (centerZ s)| ≤ 3/5 := by
    rw [abs_mul,abs_of_pos hz.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans hp
  have ha : 0 < centerA s := by
    unfold centerA
    exact mul_pos hs.1 (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [hs.1,hs.2])))
  have hb : centerA s ≤ Real.pi/2 := by
    rw [centerA,mul_sub,mul_one,← mul_div_assoc,sub_le_comm,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (Real.pi-s)]
  change clampedCandidate c s + s*(0:E).1 (clampPhase s) ≤ _
  rw [show clampedCandidate c s = candidateProfile c s from
    clampedCandidate_matches c (⟨s,hs.1.le,hs.2⟩ : PhaseInterval),candidateProfile]
  simp only [ZeroMemClass.coe_zero,ContinuousMap.zero_apply,mul_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ha.le,hb,Real.pi_lt_d2]

theorem uniform (hc : Small c) (hx : x ∈ region) : Cap (graph c x) (16/5) 2 := by
  intro s hs
  refine ⟨(profile hc hx).pos s hs.1 hs.2 |>.le,?_,(tube hc hx s hs).2⟩
  have h := (abs_le.mp (displacement hx hs c)).2
  unfold radius34 at h
  linarith only [center_cap hc hs,h,hs.2,Real.pi_lt_d2]

end
end VortexM2.Motion
