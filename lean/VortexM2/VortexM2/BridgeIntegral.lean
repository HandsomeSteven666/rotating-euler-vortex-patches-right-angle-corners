import VortexM2.BridgeEdge

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

theorem f0_cont (h : Frame P G Y) : Continuous (mellinF0 P) := by
  have hp := h.cont
  have hq : Continuous (mellinQ P) := continuous_const.sub (continuous_id'.mul hp)
  exact (hp.pow 2).div (continuous_const.add (hq.pow 2)) (fun z => by positivity)

theorem f0_bound (h : Frame P G Y) (hz : z ∈ Icc (0:ℝ) 1) :
    |mellinF0 P z| ≤ 9 := by
  rw [mellinF0,abs_of_nonneg (by positivity)]
  refine (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.bound _ hz) 2
  rw [sq_abs] at he
  exact he.trans_eq (by norm_num)

theorem primitive (h : Frame P G Y) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (cancel P) volume a b ∧
    (∫ s in a..b, cancel P s) =
      Real.log (b/a) - ∫ z in centerZ a..centerZ b, mellinF0 P z := by
  have hb' := ha.trans_le hab
  have hr (s : ℝ) (hs : s ∈ uIcc a b) : s ∈ Ioc 0 Real.pi := by
    rw [uIcc_of_le hab] at hs
    exact ⟨ha.trans_le hs.1,hs.2.trans hb⟩
  have hw : ContinuousOn centerZ (uIcc a b) := fun s hs =>
    (centerZ_deriv (hr s hs).1 (hr s hs).2).continuousAt.continuousWithinAt
  have hc : ContinuousOn centerA (uIcc a b) := fun s _ =>
    (centerA_deriv s).continuousAt.continuousWithinAt
  have hv : ContinuousOn slope (uIcc a b) :=
    ((continuousOn_const.sub (continuousOn_id.div_const _)).div hc
      (fun s hs => ((half_pos (hr s hs).1).trans_le
        (Wall.qrange (Ioc_subset_Icc_self (hr s hs))).1).ne')).mul (hw.pow 2)
  have hi := (Tip.powers ha hb').1
  have hj := (((f0_cont h).comp_continuousOn hw).mul hv).intervalIntegrable
    (a:=a) (b:=b) (μ:=volume)
  have he := intervalIntegral.integral_comp_mul_deriv (f:=centerZ) (f':=slope)
    (fun s hs => centerZ_deriv (hr s hs).1 (hr s hs).2) hv (f0_cont h)
  refine ⟨hi.sub hj,?_⟩
  rw [← he,← integral_inv_of_pos ha hb',← intervalIntegral.integral_sub hi hj]
  rfl

theorem near_pi : Tail.cut ≤ Real.pi := (show Tail.cut ≤ 1 by norm_num [Tail.cut]).trans
  (by linarith [Real.pi_gt_three])

theorem integrated_edge (h : Frame P G Y) (hm : 2 ≤ m) (hr : r ∈ Ioc 0 Tail.cut) :
    |(∫ s in r..Tail.cut, Tail.edge m s (G s)) -
      (Real.log (Tail.cut/r) - ∫ z in centerZ r..centerZ Tail.cut, mellinF0 P z)| ≤
    610*Tail.cut := by
  obtain ⟨hj,he⟩ := primitive h hr.1 hr.2 near_pi
  have hi : IntervalIntegrable (fun s => Tail.edge m s (G s)) volume r Tail.cut := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
    exact (Tail.edge_i m h.meas h.cap ⟨hr.1,hr.2.trans near_pi⟩).1.mono_set
      (Ioc_subset_Ioc_right near_pi)
  rw [← he,← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
  have hh : ∀ s ∈ uIoc r Tail.cut, ‖Tail.edge m s (G s) - cancel P s‖ ≤ 610 := by
    rw [uIoc_of_le hr.2]
    intro s hs
    rw [Real.norm_eq_abs]
    exact edge_close h hm ⟨hr.1.trans hs.1,hs.2.trans near_pi⟩
      (hs.2.trans (by norm_num [Tail.cut]))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  linarith only [hr.1]

end
end VortexM2.Bridge
