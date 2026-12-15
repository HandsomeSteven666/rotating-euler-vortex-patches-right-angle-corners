import VortexM2.FourthEnds
import VortexM2.ArchSpeed

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

abbrev window := Icc (4/3:ℝ) (12/5)

theorem aexp : Real.exp (2/3) ∈ Icc (19/10) 2 := by
  simpa using Arch.exp_bounds (arg := 2/3) (l := 19/10) (h := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bexp : Real.exp (6/5) ∈ Icc (33/10) (3321/1000) := by
  simpa using Arch.exp_bounds (arg := 6/5) (l := 33/10) (h := 3321/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drop_range (ht : t ∈ window) : drop t ∈ Icc (301/1000) (11/20) := by
  rw [drop,neg_mul,Real.exp_neg,← one_div,mem_Icc,
    le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  have h : Real.exp (2/3) ≤ Real.exp (1/2*t) := Real.exp_le_exp.mpr (by linarith [ht.1])
  have k : Real.exp (1/2*t) ≤ Real.exp (6/5) := Real.exp_le_exp.mpr (by linarith [ht.2])
  constructor <;> linarith only [h,k,aexp.1,bexp.2]

theorem slack (ht : t ∈ window) : 7/50 < 3*rectJb (1/2) t := by
  have he := (drop_range (show (12/5:ℝ) ∈ window by norm_num [window])).1
  have h := rectJb_antitone (b := 1/2) (by norm_num) (by linarith [ht.1] : 1/(2*(1/2)) ≤ t) ht.2
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3))
  unfold rectJb
  unfold drop at he
  norm_num at he ⊢
  linarith only [he]

theorem mixed (ht : t ∈ window) :
    37/25 ≤ rectPotential (1/2) t + 3*rectJb (1/2) t := by
  let a := (12/5-t)*15/16
  let b := (t-4/3)*15/16
  have ha : 0 ≤ a := by unfold a; linarith [ht.2]
  have hb : 0 ≤ b := by unfold b; linarith [ht.1]
  have hc := convexOn_exp.2 (mem_univ (2/3:ℝ)) (mem_univ (6/5:ℝ)) ha hb
    (by unfold a b;ring)
  simp only [smul_eq_mul,show a*(2/3)+b*(6/5) = 1/2*t by unfold a b;ring] at hc
  have hd := hc.trans (add_le_add (mul_le_mul_of_nonneg_left aexp.2 ha)
    (mul_le_mul_of_nonneg_left bexp.2 hb))
  have hh : 87/25 ≤ (2+4*t)*drop t := by
    rw [drop,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    unfold a b at hd
    linarith only [hd,ht.1,ht.2]
  unfold rectPotential rectJb
  unfold drop at hh
  linear_combination hh

end
end VortexM2.Fourth
