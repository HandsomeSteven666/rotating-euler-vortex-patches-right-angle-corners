import VortexM2.CeilingRefund

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def wave (x : ℝ) := Real.log (kernelN x 0)

theorem wave_int : IntervalIntegrable wave volume 0 Real.pi := by
  by_contra h
  have he := intervalIntegral.integral_undef h
  unfold wave at he
  rw [kernelN_log_half_mean_zero] at he
  exact (neg_ne_zero.mpr (mul_pos Real.pi_pos
    (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne') he

theorem left_wave : (fun s => wave (0-s)) = wave := by
  funext s
  simp [wave,kernelN]

theorem right_wave : (fun s => wave (2*Real.pi-s)) = wave := by
  funext s
  simp [wave,kernelN,Real.cos_two_pi_sub]

theorem zero_turn (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (turn 0 d) phaseMeasure ∧
    (∫ s, turn 0 d s ∂phaseMeasure) = 0 := by
  have p := Real.pi_pos
  have h (s : ℝ) (hs : s ∈ Icc 0 Real.pi) :
      IntervalIntegrable wave volume 0 s ∧ IntervalIntegrable wave volume s Real.pi := by
    constructor
    · apply wave_int.mono_set
      rw [uIcc_of_le hs.1,uIcc_of_le p.le]
      exact Icc_subset_Icc_right hs.2
    apply wave_int.mono_set
    rw [uIcc_of_le hs.2,uIcc_of_le p.le]
    exact Icc_subset_Icc_left hs.1
  obtain ⟨i,j⟩ := h d ⟨hd.1.le,hd.2⟩
  obtain ⟨k,l⟩ := h (Real.pi-d) ⟨sub_nonneg.mpr hd.2,sub_le_self _ hd.1.le⟩
  have u := (i.comp_sub_left 0).symm
  rw [left_wave,sub_self] at u
  have v := (l.comp_sub_left (2*Real.pi)).symm
  rw [right_wave,show 2*Real.pi-Real.pi = Real.pi by ring,
    show 2*Real.pi-(Real.pi-d) = Real.pi+d by ring] at v
  have i1 := (u.trans k).comp_sub_right d
  rw [sub_add_cancel,sub_add_cancel] at i1
  have i2 := (j.trans v).comp_add_right d
  rw [sub_self,add_sub_cancel_right] at i2
  have i3 := wave_int.const_mul (2:ℝ)
  have ei : IntervalIntegrable (turn 0 d) volume 0 Real.pi := i3.sub (i1.add i2)
  refine ⟨ei.1,?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le p.le]
  change (∫ s in (0:ℝ)..Real.pi, 2*wave s-(wave (s-d)+wave (s+d))) = 0
  rw [intervalIntegral.integral_sub i3 (i1.add i2),intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_add_right,zero_add]
  have hu := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := d) wave 0
  rw [left_wave,sub_self] at hu
  have hv := intervalIntegral.integral_comp_sub_left (a := Real.pi-d) (b := Real.pi)
    wave (2*Real.pi)
  rw [right_wave,show 2*Real.pi-Real.pi = Real.pi by ring,
    show 2*Real.pi-(Real.pi-d) = Real.pi+d by ring] at hv
  linarith only [hu,hv,intervalIntegral.integral_add_adjacent_intervals i j,
    intervalIntegral.integral_add_adjacent_intervals k l,
    intervalIntegral.integral_add_adjacent_intervals u k,
    intervalIntegral.integral_add_adjacent_intervals j v]

end
end VortexM2.Ceiling
