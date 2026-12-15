import VortexM2.FlatMovement

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem log_price (ha : |a| ≤ 1) :
    (∫ u in (0:ℝ)..R, |Real.log (u-a)|) ≤ 43*R := by
  have hi (x y : ℝ) := (log_shift_intervalIntegrable a x y).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 4) (hi 4 R)]
  have he : (∫ u in (4:ℝ)..R, |Real.log (u-a)|) ≤ ∫ _u in (4:ℝ)..R, (43:ℝ) := by
    apply intervalIntegral.integral_mono_on (by linarith [big]) (hi _ _)
      (continuous_const.intervalIntegrable _ _)
    intro u hu
    have hl : 1 ≤ u-a := by linarith only [hu.1,(abs_le.mp ha).2]
    rw [abs_of_nonneg (Real.log_nonneg hl)]
    have hb := Real.log_le_log (zero_lt_one.trans_le hl)
      (by linarith only [hu.2,(abs_le.mp ha).1,big] : u-a ≤ 2*R)
    rw [Real.log_mul two_pos.ne' rp.ne'] at hb
    linarith only [hb,Real.log_two_lt_d9,logR]
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [Limit.abs_log ha,he]

theorem fee_price (ha : |a| ≤ 1) :
    IntervalIntegrable (fun u => fee (u-a)) volume 0 R ∧
    (∫ u in (0:ℝ)..R, fee (u-a)) ≤ 186*R := by
  have ha' : IntervalIntegrable (fun _ : ℝ => (100:ℝ)) volume 0 R :=
    continuous_const.intervalIntegrable _ _
  have hb := (log_shift_intervalIntegrable a 0 R).abs.const_mul (2:ℝ)
  refine ⟨ha'.add hb,?_⟩
  unfold fee
  rw [intervalIntegral.integral_add ha' hb,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul]
  linarith only [log_price ha]

theorem hull_price : IntervalIntegrable hull volume 0 R ∧
    (∫ u in (0:ℝ)..R, hull u) ≤ 850*R := by
  obtain ⟨ia,ha⟩ := fee_price (a:=0) (by norm_num)
  obtain ⟨ib,hb⟩ := fee_price (a:=1) (by norm_num)
  obtain ⟨ic,hc⟩ := fee_price (a:= -1) (by norm_num)
  simp only [sub_zero] at ia ha
  simp only [sub_neg_eq_add] at ic hc
  have ih : IntervalIntegrable (fun _ : ℝ => (100:ℝ)) volume 0 R :=
    continuous_const.intervalIntegrable _ _
  have ij := ia.const_mul (2:ℝ)
  refine ⟨((ij.add ib).add ic).add ih,?_⟩
  unfold hull
  rw [intervalIntegral.integral_add ((ij.add ib).add ic) ih,intervalIntegral.integral_add
    (ij.add ib) ic,intervalIntegral.integral_add ij ib,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul]
  linarith only [ha,hb,hc,rp]

theorem drift_cost (h : Tiny d) :
    (∫ u in (0:ℝ)..R, 42*start d*hull u) ≤ 1/10^12 := by
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hull_price.2
    (mul_nonneg (by norm_num) h.mem.1.le)).trans ?_
  rw [start,show 42*(R*d)*(850*R) = 35700*R^2*d by ring]
  exact (mul_le_mul_of_nonneg_left (Tail.tiny h.angle.1 h.large)
    (by norm_num [R])).trans (by norm_num [R])

end
end VortexM2.Flat
