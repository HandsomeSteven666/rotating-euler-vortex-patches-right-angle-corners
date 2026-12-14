import VortexM2.MotionCost

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

def cutoff (d : ℝ) := min (4*d) Real.pi

theorem cut (hd : d ∈ Ioc 0 Real.pi) :
    0 < cutoff d ∧ cutoff d ≤ 4*d ∧ cutoff d ≤ Real.pi :=
  ⟨lt_min (mul_pos (by norm_num) hd.1) Real.pi_pos,min_le_left _ _,min_le_right _ _⟩

theorem shifted (hd : d ∈ Ioc 0 Real.pi) (hc : |a| ≤ 3*Real.pi) :
    IntervalIntegrable (fun s => Real.log (1+5*radius34*d/|s-a|)) volume 0 (cutoff d) := by
  have h := log_abs_shift_phase_bound (mul_pos (mul_pos
    (show (0:ℝ)<5 by norm_num) rp) hd.1) hc
  apply h.1.mono_set
  rw [uIcc_of_le (cut hd).1.le,uIcc_of_le Real.pi_pos.le]
  exact Icc_subset_Icc_right (cut hd).2.2

theorem log_est (hd : d ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (logPart d) volume 0 (cutoff d) ∧
    (∫ s in (0:ℝ)..cutoff d, logPart d s) ≤ radius34*d*364*budget := by
  have hp := hd.1
  obtain ⟨h0,h4,hπ⟩ := cut hd
  have h (c : ℝ) (hc : |c| ≤ 3*Real.pi) := shifted hd hc
  have hi : IntervalIntegrable (fun s => 4*radius34+6*radius34*d+8*radius34*s)
      volume 0 (cutoff d) := (continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hj := h d (by rw [abs_of_pos hp]; linarith [hd.2])
  have hk : IntervalIntegrable (fun s => Real.log (1+5*radius34*d/(s+d))) volume 0 (cutoff d) := by
    apply (h (-d) (by rw [abs_neg,abs_of_pos hp]; linarith [hd.2])).congr
    rw [uIoc_of_le h0.le]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (cutoff d)) measurableSet_Ioc] with s hs
    simp only [sub_neg_eq_add,abs_of_pos (add_pos_of_nonneg_of_pos hs.1.le hp)]
  have hl : IntervalIntegrable (fun s => Real.log (1+5*radius34*d/(2*Real.pi-d-s)))
      volume 0 (cutoff d) := by
    apply (h (2*Real.pi-d) (by rw [abs_le]; constructor <;> linarith [hd.2])).congr
    rw [uIoc_of_le h0.le]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (cutoff d)) measurableSet_Ioc] with s hs
    have hle : s ≤ 2*Real.pi-d := by linarith [hd.2,hs.2]
    simp only [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
  refine ⟨((hi.add (hj.const_mul 2)).add (hk.const_mul 2)).add (hl.const_mul 2),?_⟩
  unfold logPart
  rw [intervalIntegral.integral_add ((hi.add (hj.const_mul 2)).add (hk.const_mul 2)) (hl.const_mul 2),
    intervalIntegral.integral_add (hi.add (hj.const_mul 2)) (hk.const_mul 2),
    intervalIntegral.integral_add hi (hj.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  apply (near_deltaW_majorant_integral hp hd.2 rp small h0.le h4 hπ).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [hd.2,Real.pi_lt_d2]) (mul_pos rp hp).le)
    (show 0 ≤ budget by linarith [credit])

end
end VortexM2.Motion
