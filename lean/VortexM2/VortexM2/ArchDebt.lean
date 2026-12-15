import VortexM2.ArchFixed

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem positive_region (ht : 11/4 ≤ t) (hy : 0 < y) (hne : t ≠ y)
    (hs : s ∈ Icc 0 Real.pi) (h : width ≤ s ∨ 1 ≤ y) :
    0 ≤ kernelW Real.pi t s y := by
  have hc : Real.cos s ≤ (1 - Real.exp (-t))*Real.exp y/2 := by
    have hu := exp_small (x := -t) (by linarith)
    rcases h with h|h
    · nlinarith [cos_small ⟨h,hs.2⟩,Real.add_one_le_exp y]
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    nlinarith [Real.exp_le_exp.mpr h, Real.cos_le_one s]
  have iden : Real.exp t * (Real.cosh y - Real.cos s) - (Real.cosh (t-y) + Real.cos s) =
      (Real.exp t + 1) * ((1-Real.exp (-t))*Real.exp y/2 - Real.cos s) := by
    rw [Real.cosh_eq,Real.cosh_eq,Real.exp_sub,Real.exp_neg (t-y),Real.exp_sub,
      Real.exp_neg,Real.exp_neg]
    field_simp
    ring
  have hn := (mul_nonneg (show 0 ≤ Real.exp t + 1 by positivity) (sub_nonneg.mpr hc))
  rw [← iden] at hn
  have hp : 0 < Real.cosh (t-y) + Real.cos s := by
    linarith [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (sub_ne_zero.mpr hne)]
  have hl := Real.log_le_log hp (sub_nonneg.mp hn)
  rw [Real.log_mul (Real.exp_pos _).ne' (show Real.cosh y - Real.cos s ≠ 0 from (kernelN_angle_pos hy.ne' s).ne'),Real.log_exp] at hl
  rw [top_eq]
  linarith

theorem debt_bound (ht : 11/4 ≤ t) (hy : y ∈ Ioc 0 1) (s : ℝ) :
    -debt y ≤ kernelW Real.pi t s y := by
  have h1 : 0 < Real.exp y-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy.1)
  have hn : Real.cosh y - 1 = (Real.exp y - 1)^2 / (2*Real.exp y) := by
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp
    ring
  have hd : Real.cosh (t-y)+1 = (1+Real.exp (y-t))^2/(2*Real.exp (y-t)) := by
    rw [Real.cosh_eq,show t-y = -(y-t) by ring,neg_neg,Real.exp_neg]
    field_simp
    ring
  have hl := Real.log_le_log (sub_pos.mpr (Real.one_lt_cosh.mpr hy.1.ne'))
    (sub_le_sub_left (Real.cos_le_one s) (Real.cosh y))
  have hpos : 0 < Real.cosh (t-y) + Real.cos s := by
    linarith [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (show t-y ≠ 0 by linarith [hy.2])]
  have hu := Real.log_le_log hpos (add_le_add le_rfl (Real.cos_le_one s))
  rw [hn,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hl
  rw [hd,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hu
  have he := Real.log_le_log hy.1 (show y ≤ Real.exp y - 1 by linarith [Real.add_one_le_exp y])
  have hf : Real.log (1+Real.exp (y-t)) ≤ 1/6 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have hs : Real.exp (y-t) ≤ 9/50 := by
      apply (Real.exp_le_exp.mpr (show y-t ≤ -(7/4) by linarith [hy.2])).trans
      rw [Real.exp_neg,← one_div,div_le_iff₀ (by positivity)]
      have he' := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/4 by norm_num) 6
      norm_num [Finset.sum_range_succ,Nat.factorial] at he'
      linarith
    have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/6 by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith
  push_cast at hl hu
  rw [top_eq,debt]
  linarith

theorem miss {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (ht : 11/4 ≤ t) (hy : 0 < y) (hne : t ≠ y) :
    -(∫ s in (0:ℝ)..r, kernelW Real.pi t s y) ≤
      if y ≤ 1 then width*debt y else 0 := by
  let f (s : ℝ) := kernelW Real.pi t s y
  have hi : Continuous f := kernelW_angle_continuous _ _ _ hy hne
  have hw : 0 < width := by unfold width; positivity
  split
  · rename_i h
    have hh : 0 ≤ debt y := by unfold debt; linarith [Real.log_nonpos hy.le h]
    let a := min r width
    have ha : 0 ≤ a := le_min hr.1 hw.le
    have har : a ≤ r := min_le_left _ _
    have haw : a ≤ width := min_le_right _ _
    have he : 0 ≤ ∫ s in a..r, f s := by
      rcases le_total r width with h|h
      · simp [a,min_eq_left h]
      have he : a = width := min_eq_right h
      apply intervalIntegral.integral_nonneg har
      exact fun s hs => positive_region ht hy hne ⟨ha.trans hs.1,hs.2.trans hr.2⟩
        (Or.inl (he.symm.trans_le hs.1))
    have hb := intervalIntegral.integral_mono_on ha
      ((continuous_const : Continuous (fun _ : ℝ => -debt y)).intervalIntegrable (μ := volume) 0 a)
      (hi.intervalIntegrable _ _) (fun x _ => debt_bound ht ⟨hy,h⟩ x)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hb
    change -(∫ s in (0:ℝ)..r, f s) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ a)
      (hi.intervalIntegrable a _)]
    nlinarith [mul_le_mul_of_nonneg_right haw hh]
  · rename_i h
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hr.1
      (fun s hs => positive_region ht hy hne ⟨hs.1,hs.2.trans hr.2⟩ (Or.inr (lt_of_not_ge h).le)))

#print axioms miss

end
end VortexM2.Arch
