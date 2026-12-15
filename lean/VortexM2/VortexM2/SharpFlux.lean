import VortexM2.SharpMargin
import VortexM2.LayerGap

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Source

theorem base_flux (m : ℕ) (hg : G ∈ Cell.band m) (hy : 0 < y) :
    weight m y*(Real.pi-cutHeight G y) ≤ horiz G (V m) y := by
  unfold horiz V
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (wpos m y).le
  have h := u_section (cutHeight G y) hy
  rw [Vertical.width] at h
  linarith only [h,(jbound (layer_cut m hg.2 1 y).1 0 hy).1]

theorem flux_low (hm : 5 ≤ m) (hg : G ∈ Cell.band m) : 1/6 ≤ flux m G := by
  let f (y : ℝ) := 4/5*(Real.pi-2*y)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨i,hi⟩ := clip_ok hc (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioc 0 (8/5))
  obtain ⟨j,hj⟩ := horizontal (f := V m) hg.2 (uint_rectangle m (8/5))
  have h : (∫ y, clip (1/2) f y ∂heightMeasure (8/5)) ≤
      ∫ y, horiz G (V m) y ∂heightMeasure (8/5) := by
    apply integral_mono_ae i j
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 (8/5))
      measurableSet_Ioc] with y hy
    apply le_trans _ (base_flux m hg hy.1)
    unfold clip
    rcases le_or_gt y (1/2) with hx|hx
    · have ha : y ∈ Ioc 0 (1/2) := ⟨hy.1,hx⟩
      rw [indicator_of_mem ha]
      have hb : 2/(m:ℝ) ≤ 2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (show (5:ℝ) ≤ m by exact_mod_cast hm)
      have hw : 4/5 ≤ weight m y := by
        unfold weight
        linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*y),
          mul_le_mul_of_nonneg_right hb hy.1.le,hx]
      exact mul_le_mul hw (sub_le_sub_left (half_cut hg ha).2 _)
        (by linarith [Real.pi_gt_three]) (wpos m _).le
    rw [indicator_of_not_mem (show y ∉ Ioc 0 (1/2) from fun e => hx.not_le e.2)]
    exact mul_nonneg (wpos m _).le (sub_nonneg.mpr (layer_cut m hg.2 1 y).1.2)
  rw [hi] at h
  unfold f at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id] at h
  rw [Source.flux_eq m hg.2.measurable ((Cell.walls m).cap hg),hj,
    one_div (2*Real.pi),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [h,Real.pi_gt_three]

theorem credit (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (ht : t ∈ Ioc 0 (8/5)) :
    1/5*t^2 ≤ 4*Real.pi*((t-height m t)*flux m G) := by
  have h : 1/6 ≤ flux m G := flux_low hm hg
  have h1 : t^2/10 ≤ t-height m t := by
    linarith only [Layer.height_gap (by omega : 1 ≤ m) hu ht]
  have hi := mul_le_mul h1 h (by norm_num) (by linarith [sq_nonneg t])
  linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg t)]

#print axioms flux_low

end
end VortexM2.Sharp
