import VortexM2.ContactArcMassCap

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

open scoped Topology in
theorem derivative_mass (hr : r ∈ Icc 0 Real.pi) (hz : 0 < z) :
    2*curvature r z*z ≤ J r 0 z := by
  have ht : Tendsto (fun x : ℝ => 2*curvature r z*(z-x)) (𝓝[>] 0)
      (𝓝 (2*curvature r z*(z-0))) :=
    (show Continuous (fun x : ℝ => 2*curvature r z*(z-x)) by fun_prop).continuousWithinAt
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds]
    with x hx h
  have hx' : 0 < x := hx
  exact (changeJ hr hx' h.le).1.trans (sub_le_self _ (jbound hr 0 hx').1)

theorem ratio_mass (hr : r ∈ Icc 0 Real.pi) (hz : 0 < z) (h : z ≤ y) :
    z*J r 0 y ≤ y*J r 0 z := by
  linarith only [mul_le_mul_of_nonneg_left (changeJ hr hz h).2 hz.le,
    mul_le_mul_of_nonneg_right (derivative_mass hr hz) (sub_nonneg.mpr h)]

theorem front_fee (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) (hu : v ≤ y) :
    J r 0 y*(y^2-v^2) ≤ 2*y*(F r 0 y-F r 0 v) := by
  have hh := growth (f := fun z => J r 0 y*z^2) (g := fun z => 2*y*F r 0 z) hu (by
    intro z hz
    have hp := hv.trans_le hz.1
    refine ⟨_,_,(hasDerivAt_pow 2 z).const_mul _,(dF 0 hr hp).const_mul _,?_⟩
    norm_num
    linarith only [ratio_mass hr hp hz.2])
  dsimp only at hh
  linarith only [hh]

def tariff (t y : ℝ) :=
  clip (t/2) (fun z => 364/100*t+63/10*(t-2*z)) y +
  (Ioc (t/2) t).indicator (fun z => 182/100*t^2*z⁻¹) y

theorem tariff_bound (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) (hh : y < t) :
    weight m y*loss (cutHeight G y) t y ≤ tariff t y := by
  let r := cutHeight G y
  have hr := (layer_cut m hg.2 t y).1
  have hp := hy.1
  have ht := hp.trans hh
  have hv := sub_pos.mpr hh
  have hm := mass_ceiling hg hy
  have hl : 0 ≤ loss (cutHeight G y) t y :=
    (mul_nonneg (mul_nonneg two_pos.le hv.le) (jbound hr 0 hp).1).trans (front hr hp hh).1
  refine (mul_le_of_le_one_left hl (weight_le m hp.le)).trans ?_
  rw [tariff,clip,loss,abs_of_pos hv]
  rcases le_or_gt y (t/2) with h|h
  · rw [indicator_of_mem (show y ∈ Ioc 0 (t/2) from ⟨hp,h⟩),
      indicator_of_not_mem (show y ∉ Ioc (t/2) t from fun e => e.1.not_le h),add_zero]
    have hv' : y ≤ t-y := by linarith
    have hb : J r 0 (t-y) ≤ 63/10 := by
      unfold r
      linarith only [(jbound hr 0 hv).2,Real.pi_lt_d2]
    unfold r at hb
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hv'),
      (change hr hp hv').2,mul_le_mul_of_nonneg_left hm ht.le]
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun e => h.not_le e.2),
    indicator_of_mem (show y ∈ Ioc (t/2) t from ⟨h,hh.le⟩),zero_add,
    ← div_eq_mul_inv,le_div_iff₀ hp]
  linarith only [front_fee hr hv (by linarith : t-y ≤ y),
    mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

end
end VortexM2.ContactArc
