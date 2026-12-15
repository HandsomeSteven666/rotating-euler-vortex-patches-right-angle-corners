import VortexM2.SixCalm

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem refund (hy : y ∈ Icc (12/5) roof) :
    4/25*(y-12/5) ≤ value false y - weighted calm y := by
  have hs : 32/100 ≤ weight 6 y :=
    (by norm_num : (32:ℝ)/100 ≤ 32195/100000).trans
      (wR.1.trans (Vertical.wanti (by decide : 1 ≤ 6) hy.2))
  have h : (y-12/5)/2 ≤ Real.log (1+Real.exp (-(2*(roof-y)))) := by
    rw [show y-12/5 = 1-(roof-y) by unfold roof;ring]
    exact extra _
  rw [value,weighted,← mul_sub,calm_id,add_sub_cancel_left]
  exact le_trans (le_of_eq (by ring : (4:ℝ)/25*(y-12/5) = 32/100*((y-12/5)/2)))
    (mul_le_mul hs h (div_nonneg (sub_nonneg.mpr hy.1) two_pos.le) (Vertical.wpos _ _).le)

theorem total_calm : area calm roof ≤ -78/100 := by
  have hx : (12/5:ℝ) ∈ Icc 0 roof := by norm_num [roof]
  obtain ⟨i,j⟩ := parts (full false).1 hx
  have h0 : IntervalIntegrable (fun _ => (12/5:ℝ)) volume (12/5) roof :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun y => y) volume (12/5:ℝ) roof :=
    continuous_id'.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hx.2 ((h1.sub h0).const_mul (4/25:ℝ))
    (j.sub (calm_int _ _)) (fun _ hy => refund hy)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h1 h0,
    integral_id,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_sub j (calm_int _ _)] at h
  have hl := cost_le hx
  have he : cost false roof ≤ -7/10 := (full false).2
  unfold cost at he hl
  unfold area at hl ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals i j] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (calm_int _ (12/5)) (calm_int _ _)]
  unfold roof at h he ⊢
  linarith only [hl,he,h]

theorem log_hi (hx : 0 ≤ x) : Real.log (Real.cosh x) ≤ x := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos _),Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (neg_le_self hx)]

theorem calm_pos (hy : y ∈ Icc seam roof) : 0 ≤ calm y := by
  have hp : 0 ≤ shift := (by norm_num : (0:ℝ) ≤ 8536/10000).trans shifts.1
  have ha := mul_le_mul_of_nonneg_left (Arch.U_upper y) hp
  have hl := Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos (-(2*(y-level)))).le)
  have he := log_hi (sub_nonneg.mpr hy.2)
  have ht := shifts.2
  have hh : 11/4 ≤ y := hy.1
  rw [calm,log_add (y-level)]
  unfold level Probe.level at hl ⊢
  unfold roof at he ⊢
  have huu : shift * kernelU Real.pi y ≤ 1708/1000 := ha.trans
    ((mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have hlog : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  linarith! only [huu,hl,he,hh,hlog]

theorem long_B (hx : x ∈ Icc seam roof) : area calm x ≤ -78/100 := by
  have hn : 0 ≤ ∫ y in x..roof, weighted calm y := by
    apply intervalIntegral.integral_nonneg hx.2
    exact fun _ hy => mul_nonneg (Vertical.wpos _ _).le (calm_pos ⟨hx.1.trans hy.1,hy.2⟩)
  have h := total_calm
  unfold area at h ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (calm_int 0 x) (calm_int x _)] at h
  exact (le_add_of_nonneg_right hn).trans h

end
end VortexM2.Six
