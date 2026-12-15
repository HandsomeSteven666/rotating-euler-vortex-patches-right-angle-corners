import VortexM2.CeilingCenter

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem old_upper (hs : s ∈ Ioc 0 Real.pi)
    (h : Wall.P poly (centerZ s) ≤ a) (ha : 0 ≤ a) : old s ≤ (a+1/100)*s := by
  have hz := centerZ_range hs.1 hs.2
  have he := (abs_le.mp (err (z := centerZ s) ⟨hz.1.le,hz.2⟩)).2
  obtain ⟨hl,hu⟩ := Wall.qrange ⟨hs.1.le,hs.2⟩
  rw [Corner.value hs,mul_comm]
  exact (mul_le_mul_of_nonneg_right (show 1-centerZ s*centerPolynomial oldCoefficients (centerZ s)
    ≤ a+1/100 by linarith only [he,h,hz.2]) ((half_pos hs.1).le.trans hl)).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

theorem zone_box (hd : d ∈ Zone) : old d ∈ Icc d (134/100*d) := by
  have hz := Wall.z6 (phase hd) hd.2
  have he := Wall.upper (l := 13300) local_check.1 (by decide) (by decide)
    (z := centerZ d) (by norm_num; exact hz)
  norm_num at he
  exact ⟨short ⟨hd.1,by linarith [hd.2]⟩,by
    linarith only [old_upper (phase hd) he (by norm_num)]⟩

theorem zone_floor (hd : d ∈ Zone) (hl : 1/200 ≤ d) : 6/5*d ≤ old d := by
  have hp := hd.1
  have hu := hd.2
  have ha := Wall.qfrac (r := 99/100) hp.le (by linarith [Real.pi_gt_three])
  have hh : 1/8 ≤ centerZ d := by
    have he : Real.exp 7 ≥ 800 := by
      rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Tip.exp1 7)
    have hx : Real.exp (-7) ≤ centerArg d := by
      rw [Real.exp_neg,← one_div]
      refine le_trans (one_div_le_one_div_of_le (by norm_num) he) ?_
      rw [centerArg,le_div_iff₀ Real.pi_pos]
      linarith only [ha,hl,Real.pi_lt_d2]
    have hy := (Real.le_log_iff_exp_le (centerArg_pos hp (phase hd).2)).mpr hx
    have hz := (centerZ_range hp (phase hd).2).1
    rw [centerZ,if_neg hp.ne',inv_pos] at hz
    rw [centerZ,if_neg hp.ne',← one_div]
    exact one_div_le_one_div_of_le hz (by linarith)
  have hz := Wall.z6 (phase hd) hd.2
  have hc := Layer.cells_ok (p := Wall.mul (-1) poly) (l := -12200)
    (n := 24) (a := 3) (j := 1) (by decide) (by decide) (by simpa using local_check.2.2)
    (z := centerZ d) (by norm_num; exact ⟨hh,hz.2⟩)
  have hf := (abs_le.mp (err (z := centerZ d) ⟨hz.1,by linarith [hz.2]⟩)).1
  have ht : 122/100 ≤ Wall.P poly (centerZ d) := by
    unfold Wall.P at hc ⊢
    rw [Wall.mul_val] at hc
    norm_num [Wall.unit] at hc ⊢
    linarith only [hc]
  have hi : 1215/1000 ≤ 1-centerZ d*centerPolynomial oldCoefficients (centerZ d) := by
    linarith only [hf,ht,hz.2]
  rw [Corner.value (phase hd)]
  linarith only [mul_le_mul ha hi (by norm_num) (by linarith only [ha,hp]),hp]

theorem source_box (hs : s ∈ Ioc 0 (1/4)) : old s ∈ Icc s (185/100*s) := by
  have h : s ∈ Ioc 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  have he : Real.exp (5/3) ≤ 6 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (1/3))
    rw [← Real.exp_add,show (5:ℝ)/3+1/3=1+1 by norm_num,Real.exp_add]
    linarith only [pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 2,Real.add_one_le_exp (1/3)]
  have hx := Wall.zbound h (show (0:ℝ) < 8/3 by norm_num) (by
    rw [show (1:ℝ)-8/3=-(5/3) by norm_num,Real.exp_neg]
    exact le_trans (by linarith [hs.2] : 2/3*s ≤ (6:ℝ)⁻¹) (inv_anti₀ (Real.exp_pos _) he))
  have hh := Wall.upper (l := 18400) local_check.2.1 (by decide) (by decide)
    (z := centerZ s) (by norm_num at hx ⊢;exact hx)
  norm_num at hh
  exact ⟨short ⟨hs.1,by linarith [hs.2]⟩,by
    linarith only [old_upper h hh (by norm_num)]⟩

end
end VortexM2.Ceiling
