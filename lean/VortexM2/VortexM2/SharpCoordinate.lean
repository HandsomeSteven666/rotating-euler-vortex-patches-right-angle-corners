import VortexM2.SharpMargin

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Wall

abbrev Zone := Ioc (1/10000:ℝ) (1/1000)

theorem span (hd : d ∈ Zone) : d ∈ Span :=
  ⟨lt_trans (by norm_num) hd.1,hd.2⟩

theorem base_floor (hd : d ∈ Zone) : 999/1000*d ≤ centerA d :=
  qfrac (span hd).1.le (by linarith [hd.2,Real.pi_gt_three])

theorem coord_hi (hd : d ∈ Span) : centerZ d ≤ 4/33 := by
  have he := pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 7
  have hi : Real.exp (1/4) ≤ 13/10 := by
    have h := Real.exp_bound' (x := (1/4:ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have hh : Real.exp (29/4) ≤ 1500 := by
    rw [show (29/4:ℝ) = (7:ℕ)*1+1/4 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul he hi (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  have hz := Wall.zbound (phase hd) (show (0:ℝ) < 33/4 by norm_num) (by
    rw [show (1:ℝ)-33/4= -(29/4) by norm_num,Real.exp_neg]
    exact le_trans (b := (1500:ℝ)⁻¹) (by linarith [hd.2])
      (inv_anti₀ (Real.exp_pos _) hh))
  linarith [hz.2]

theorem coord_lo (hd : d ∈ Zone) : 3/33 ≤ centerZ d := by
  have hs := span hd
  have hp := phase hs
  have he : 20000 ≤ Real.exp 10 := by
    rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Tip.exp1 10)
  have hl : -10 ≤ Real.log (centerArg d) := by
    apply (Real.le_log_iff_exp_le (centerArg_pos hp.1 hp.2)).mpr
    rw [Real.exp_neg]
    apply le_trans (inv_anti₀ (by norm_num) he)
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [base_floor hd,hd.1,Real.pi_lt_d2]
  have h := (centerZ_range hp.1 hp.2).1
  rw [centerZ,if_neg hp.1.ne',inv_pos] at h
  rw [centerZ,if_neg hp.1.ne',← one_div,le_div_iff₀ h]
  linarith

end
end VortexM2.Sharp
