import VortexM2.WedgeScale

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def loss (r t y : ℝ) := t*J r 0 y - (F r 0 y - F r 0 |t-y|)
def net (r d t y : ℝ) := gainA r |t-y| d - loss r t y

theorem change (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) (hxy : x ≤ y) :
    J r 0 x*(y-x) ≤ F r 0 y-F r 0 x ∧ F r 0 y-F r 0 x ≤ J r 0 y*(y-x) :=
  ⟨lower_change hr hx hxy (fun _ hz => jmono hr hx (hx.trans_le hz.1) hz.1),
   upper_change hr hx hxy (fun _ hz => jmono hr (hx.trans_le hz.1) (hx.trans_le hxy) hz.2)⟩

theorem front (hr : r ∈ Icc 0 Real.pi) (hy : 0 < y) (h : y < t) :
    2*(t-y)*J r 0 y ≤ loss r t y ∧ loss r t y ≤ 4*Real.pi*t := by
  have hv := sub_pos.mpr h
  have hj := jbound hr 0 hy
  have hj' := jbound hr 0 hv
  rw [loss,abs_of_pos hv]
  rcases le_total (t-y) y with h1|h1
  · obtain ⟨h2,h3⟩ := change hr hv h1
    have h4 := mul_nonneg hj'.1 (sub_nonneg.mpr h1)
    constructor
    · linarith
    linarith only [h2,h4,mul_le_mul_of_nonneg_right hj.2 (hy.trans h).le,
      mul_pos Real.pi_pos (hy.trans h)]
  obtain ⟨h2,h3⟩ := change hr hy h1
  constructor
  · linarith
  have h5 := mul_le_mul hj'.2 (by linarith : t-y-y ≤ t) (sub_nonneg.mpr h1)
    (by positivity : 0 ≤ 2*Real.pi)
  linarith only [h3,h5,mul_le_mul_of_nonneg_right hj.2 (hy.trans h).le]

theorem dmass (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) :
    HasDerivAt (J r 0) (2*curvature r x) x := by
  have h := dJ 0 hr hx
  rwa [tilt,sub_zero,add_zero,← two_mul] at h

theorem anti (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) (hxy : x ≤ y) :
    curvature r y ≤ curvature r x := by
  have hc := Real.cosh_le_cosh.mpr (show |x| ≤ |y| by
    rwa [abs_of_pos hx,abs_of_pos (hx.trans_le hxy)])
  exact div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)
    (kernelN_angle_pos hx.ne' _) (sub_le_sub_right hc _)

theorem changeJ (hr : r ∈ Icc 0 Real.pi) (hx : 0 < x) (hxy : x ≤ y) :
    2*curvature r y*(y-x) ≤ J r 0 y-J r 0 x ∧
    J r 0 y-J r 0 x ≤ 2*curvature r x*(y-x) := by
  have h (z : ℝ) (hz : z ∈ Icc x y) := dmass hr (hx.trans_le hz.1)
  constructor
  · apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
      (fun z hz => (h z hz).continuousAt.continuousWithinAt)
      (fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      _ x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
    intro z hz
    have h' : z ∈ Icc x y := interior_subset hz
    rw [(h z h').deriv]
    exact mul_le_mul_of_nonneg_left (anti hr (hx.trans_le h'.1) h'.2) two_pos.le
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    _ x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  intro z hz
  have h' : z ∈ Icc x y := interior_subset hz
  rw [(h z h').deriv]
  exact mul_le_mul_of_nonneg_left (anti hr hx h'.1) two_pos.le

theorem back (hr : r ∈ Icc 0 Real.pi) (ht : 0 < t) (h : t < y) :
    t^2/2*curvature r y ≤ loss r t y ∧ loss r t y ≤ 2*t^2*curvature r (y-t) := by
  have hp := sub_pos.mpr h
  have hx : y-t ≤ y-t/2 := by linarith
  have hy : y-t/2 ≤ y := by linarith
  rw [loss,abs_of_neg (sub_neg.mpr h),neg_sub]
  constructor
  · have hh := (changeJ hr (hp.trans_le hx) hy).1
    linarith only [(change hr hp hx).2,(change hr (hp.trans_le hx) hy).2,
      mul_le_mul_of_nonneg_right hh ht.le]
  linarith only [(change hr hp (hx.trans hy)).1,
    mul_le_mul_of_nonneg_right (changeJ hr hp (hx.trans hy)).2 ht.le]
#print axioms back

end
end VortexM2.Wedge
