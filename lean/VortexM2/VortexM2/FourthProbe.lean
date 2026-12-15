import VortexM2.FourthReduction

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

abbrev low : ℝ := 2/3
abbrev high : ℝ := 16/15

theorem gap : height 4 low + height 4 high ≤ height 4 roof := by
  have hl : Real.exp (1/3) ∈ Icc (1395/1000) (1396/1000) := by
    simpa using Arch.exp_bounds (arg := 1/3) (l := 1395/1000) (h := 1396/1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu : Real.exp (8/15) ∈ Icc (1704/1000) (1705/1000) := by
    simpa using Arch.exp_bounds (arg := 8/15) (l := 1704/1000) (h := 1705/1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr : Real.exp (6/5) ∈ Icc (3320/1000) (3321/1000) := by
    simpa using Arch.exp_bounds (arg := 6/5) (l := 3320/1000) (h := 3321/1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := one_div_le_one_div_of_le (Real.exp_pos _) hl.2
  have h2 := one_div_le_one_div_of_le (Real.exp_pos _) hu.2
  have h3 := one_div_le_one_div_of_le (by norm_num) hr.1
  unfold height weight low high roof
  rw [show -(2/((4:ℕ):ℝ))*(2/3) = -(1/3) by norm_num,
    show -(2/((4:ℕ):ℝ))*(16/15) = -(8/15) by norm_num,
    show -(2/((4:ℕ):ℝ))*(12/5) = -(6/5) by norm_num,
    Real.exp_neg,Real.exp_neg,Real.exp_neg]
  norm_num at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem two_tests (hg : G ∈ profiles)
    (ha : H 4 G a low ≤ 0) (hb : H 4 G b high ≤ 0)
    (hu : potential 4 G Real.pi roof ≤ potential 4 G a low + potential 4 G b high) :
    H 4 G Real.pi roof ≤ 0 := by
  have hf := (flux_bounds (by decide : 1 ≤ 4) hg.2.measurable
    (fun _ h h' => (interior_height cone hg ⟨h,h'⟩).1)
    (fun s h => (cone.cap hg s h).2.1)).1
  unfold H at ha hb ⊢
  linarith only [hu,ha,hb,mul_le_mul_of_nonneg_right gap hf.le]

end
end VortexM2.Fourth
