import VortexM2.WedgeAngle

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

theorem jbound (hr : r ∈ Icc 0 Real.pi) (d : ℝ) (hv : 0 < v) :
    J r d v ∈ Icc 0 (2*Real.pi) := by
  have h (a b : ℝ) := (pc d hv.ne').intervalIntegrable (μ := volume) a b
  have hh (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ s in a..b, pair d v s :=
    intervalIntegral.integral_nonneg hab (fun s _ => pair_nn _ s hv)
  have hf := full d hv
  have h0 := intervalIntegral.integral_add_adjacent_intervals
    (h 0 r) (h _ Real.pi)
  unfold J at *
  exact ⟨hh _ _ hr.2,by linarith only [hh _ _ hr.1,h0,hf]⟩

theorem jmono (hr : r ∈ Icc 0 Real.pi) : MonotoneOn (J r 0) (Ioi 0) :=
  increasing hr ⟨le_rfl,(half_pos Real.pi_pos).le⟩ hr.1

theorem crude (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) (hv : 0 < v) :
    gainA r v d ≤ 22*d := by
  have hp := add_pos hv hd.1
  have hu : gainA r (v+d) d ≤ 14*d := by
    apply up_gain r hp hd.1.le
    intro x hx
    have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1,hx.2.trans hd.2⟩
    apply (sandwich _ _ hp).2.trans
    rw [div_le_iff₀ (kernelN_angle_pos hp.ne' _)]
    have h1 := angular (show |r-x| ≤ Real.pi by rw [abs_le]; constructor <;>
      linarith [hr.1,hr.2,hx'.1,hx'.2]) (v+d)
    have h2 := radial (r-x) (v+d)
    have h3 := mul_le_mul (sin_up hr.1) (sin_up hx.1)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2) hr.1
    linarith only [h1,h2,h3,sq_nonneg (r-2*x),
      pow_le_pow_left₀ hx.1 (show x ≤ v+d by linarith [hx.2]) 2]
  have ha := lower_change (d := 0) hr hv (le_add_of_nonneg_right hd.1.le)
    (D := 0) (fun z hz => (jbound hr _ (hv.trans_le hz.1)).1)
  have hb := (convex_Icc v (v+d)).image_sub_le_mul_sub_of_deriv_le
    (f := F r d) (C := 2*Real.pi)
    (fun z hz => (dF _ hr (hv.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => (dF _ hr (hv.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have hz' := hv.trans_le (interior_subset hz).1
      rw [(dF _ hr hz').deriv]; exact (jbound hr _ hz').2)
    v (left_mem_Icc.mpr (by linarith [hd.1])) (v+d)
    (right_mem_Icc.mpr (by linarith [hd.1])) (by linarith [hd.1])
  unfold gainA at *
  linarith only [ha,hb,hu,mul_le_mul_of_nonneg_right pi4.le hd.1.le]

def curvature (r v : ℝ) := Real.sin r / kernelN r v

theorem kn (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) : 0 ≤ curvature r v :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2) (kernelN_angle_pos hv.ne' _).le

theorem far_upper (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (hdv : d ≤ v) (hy : y ∈ Ioc 0 12) (hvy : y ≤ 2*v) :
    gainA r v d ≤ (18000000*d*curvature r y)*d := by
  have hp := hd.1.trans_le hdv
  apply up_gain r hp hd.1.le
  intro x hx
  have hn := far_den hr ⟨hx.1,hx.2.trans hd.2⟩ (hx.2.trans hdv) hvy ⟨hy.1.le,hy.2⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
  apply (sandwich _ _ hp).2.trans
  have hN := kernelN_angle_pos hy.1.ne' r
  rw [curvature,← mul_div_assoc,div_le_div_iff₀ (kernelN_angle_pos hp.ne' _) hN]
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_left ((sin_up hx.1).trans hx.2) hs) hn
    hN.le (mul_nonneg hs hd.1.le)]
#print axioms far_upper

end
end VortexM2.Wedge
