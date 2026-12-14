import VortexM2.MotionSegment

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

def roof (d s : ℝ) :=
  (Ioc 0 (cutoff d)).indicator (near d) s + (Ioc (cutoff d) Real.pi).indicator (far d) s

theorem priced (hm : 2 ≤ m) (h : Move d s t y u z) (hπ : s < Real.pi) :
    cost m d s t y u z ≤ roof d s := by
  unfold roof
  rcases le_or_gt s (cutoff d) with hx|hx
  · rw [indicator_of_mem (show s ∈ Ioc 0 (cutoff d) from ⟨h.hs.1.1,hx⟩),
      indicator_of_not_mem (show s ∉ Ioc (cutoff d) Real.pi from fun e => e.1.not_le hx),add_zero]
    exact cost_near hm h (hx.trans (cut h.hd).2.1) hπ
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (cutoff d) from fun e => hx.not_le e.2),
    indicator_of_mem (show s ∈ Ioc (cutoff d) Real.pi from ⟨hx,hπ.le⟩),zero_add]
  apply cost_far hm h
  exact ((min_lt_iff.mp hx).resolve_right (not_lt.mpr hπ.le)).le

theorem limit (hL : 1 ≤ a) :
    (1820*budget+12960)+(2520+700*a) ≤ 4*Real.pi*a*(260*budget) := by
  have hh : 0 < budget := by linarith [credit]
  have hp : 0 < a := by linarith
  linarith only [mul_le_mul_of_nonneg_left hL hh.le,
    mul_le_mul_of_nonneg_left credit hp.le,hL,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_pos hp hh).le]

theorem roof_int (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (roof d) μ ∧
    (∫ s, roof d s ∂μ) ≤ 4*Real.pi*den d*(260*radius34*budget) := by
  obtain ⟨h0,_,hπ⟩ := cut hd
  obtain ⟨i,hi⟩ := near_int hd
  obtain ⟨j,hj⟩ := far_int hd
  obtain ⟨ia,ha⟩ := Tip.onPhase le_rfl h0.le hπ i
  obtain ⟨ib,hb⟩ := Tip.onPhase h0.le hπ le_rfl j
  refine ⟨ia.add ib,?_⟩
  unfold roof
  rw [integral_add ia ib,ha,hb]
  unfold den
  have hl : 1 ≤ endpointWeight d := endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1
  linarith only [hi,hj,mul_le_mul_of_nonneg_left (limit hl) (mul_nonneg rp.le (sq_nonneg d))]

def base (d s : ℝ) := d*(5*env d s + 150)
theorem base_int (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (base d) μ ∧ (∫ s, base d s ∂μ) ≤ 4*Real.pi*d*endpointWeight d*310 := by
  obtain ⟨hi,he⟩ := env_int hd
  have hj : Integrable (fun _ : ℝ => (150:ℝ)) μ := (continuous_const.intervalIntegrable _ _).1
  have hh : (∫ _ : ℝ, (150:ℝ) ∂μ) = Real.pi*150 := by
    rw [μ,← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero]
  refine ⟨((hi.const_mul 5).add hj).const_mul d,?_⟩
  unfold base
  rw [integral_const_mul,integral_add (hi.const_mul 5) hj,integral_const_mul,hh]
  have hl : 1 ≤ endpointWeight d := endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1
  have ha := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
  rw [show 4*Real.pi*d*endpointWeight d*310 = d*(1240*(Real.pi*endpointWeight d)) by ring]
  apply mul_le_mul_of_nonneg_left _ hd.1.le
  apply (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 5))
    (Real.pi*150)).trans
  linarith only [ha,Real.pi_gt_three]

end
end VortexM2.Motion
