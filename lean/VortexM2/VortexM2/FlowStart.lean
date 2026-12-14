import VortexM2.FlowSource

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

variable {n i j : ℕ} {r : Slot}

theorem exp6 : 145 ≤ Real.exp 6 := by
  have hh : 5/2 ≤ Real.exp 1 := by
    calc
      _ ≤ ((9:ℝ)/8)^8 := by norm_num
      _ ≤ (Real.exp (1/8))^8 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1/8)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact le_trans (by norm_num : (145:ℝ) ≤ (5/2)^6) (pow_le_pow_left₀ (by norm_num) hh _)

theorem at_zero (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) : funCol m s ≤ 8 := by
  let D := 1-Real.cos s
  let H := Cell.top m s
  have hd : s^2 ≤ 8*D := by
    have h := Wedge.angular (show |s| ≤ Real.pi by rw [abs_of_pos hs.1]; exact hs.2) 0
    simpa [kernelN,D] using h
  have hD : 0 < D := by linarith only [hd,sq_pos_of_pos hs.1]
  have hH : H ∈ Ioc 0 (8/5) := interior_height (G := Cell.top m) (Cell.walls m) (top_mem m) hs
  have hh : H ≤ 7/5*s := ((Cell.walls m).cap (top_mem m) s hs).2.2
  have h2 : H^2 ≤ 2*s^2 := by
    linarith only [pow_le_pow_left₀ hH.1.le hh 2,sq_nonneg s]
  have h3 : Real.cosh 2 ≤ 9 := by
    have he : Real.exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      exact (mul_self_le_mul_self (Real.exp_pos _).le Wall.exp_one).trans (by norm_num)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_one_iff.mpr (by norm_num : -(2:ℝ) ≤ 0)]
  have he : den D H ≤ 145*D := by
    unfold den
    linarith only [cosh_sub_one_quad hH.1.le (by linarith [hH.2] : H ≤ 2),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg H),h2,hd]
  have hl : Real.log (den D H/D) ≤ 6 := (Real.log_le_iff_le_exp
    (div_pos (pos hD _) hD)).mpr (((div_le_iff₀ hD).mpr he).trans exp6)
  have hv : height m H ≤ H := by
    rw [height,weight,div_le_iff₀ (Vertical.rate_pos hm)]
    linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*H)]
  have hc : 0 ≤ correction H (den D H) := by
    have := pos hD H
    unfold correction
    positivity
  apply (at_source hm hD le_rfl (show H ∈ Icc 0 H from ⟨hH.1.le,le_rfl⟩) hH.1).trans
  unfold column
  linarith only [hl,hv,hH.2,mul_nonneg (sub_nonneg.mpr (weight_le m hH.1.le)) hc]

theorem inside (_hn : 1 ≤ n) (hi : i ≤ n) : edge n i ∈ Icc 0 Real.pi := by
  rcases Nat.eq_zero_or_pos i with h|h
  · rw [h,zero]; exact left_mem_Icc.mpr Real.pi_pos.le
  exact Ioc_subset_Icc_self (span h hi)

theorem integrable (m : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    IntervalIntegrable (funCol m) volume (edge n i) (edge n j) := by
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr (fun_int m)
  apply he.mono_set
  rw [uIcc_of_le Real.pi_pos.le]
  exact uIcc_subset_Icc (inside hn hi) (inside hn hj)

theorem first (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ s in (edge n 0)..(edge n 1), funCol m s) ≤ unit n*(8*10^6) := by
  have h := apart hn 0
  have hi : (∫ s in (edge n 0)..(edge n 1), funCol m s) ≤ (∫ _ in (edge n 0)..(edge n 1), (8:ℝ)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo h.le (integrable m hn (by omega) hn)
      (continuous_const.intervalIntegrable _ _)
    intro s hs
    rw [zero] at hs
    exact at_zero hm ⟨hs.1,hs.2.le.trans (span one_pos hn).2⟩
  have he := dist n 0
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  norm_num at he
  linarith only [hi,he]
#print axioms first

end
end VortexM2.Flow
