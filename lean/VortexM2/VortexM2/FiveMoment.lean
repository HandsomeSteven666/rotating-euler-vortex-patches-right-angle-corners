import VortexM2.FiveRemainder

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def expo (k c t : ℝ) (n : ℕ) (y : ℝ) :=
  Real.exp (-k*y) * Real.exp (c*(y-t))^n

theorem d_expo (k c t : ℝ) (n : ℕ) (y : ℝ) (h : c*n-k ≠ 0) :
    HasDerivAt (fun y => expo k c t n y / (c*n-k)) (expo k c t n y) y := by
  have he : expo k c t n = fun y => Real.exp (-k*y+n*(c*(y-t))) := by
    ext v
    rw [expo,Real.exp_add,Real.exp_nat_mul]
  simp only [he]
  convert (((((hasDerivAt_id' y).const_mul (-k)).add
    ((((hasDerivAt_id' y).sub_const t).const_mul c).const_mul (n:ℝ))).exp).div_const (c*n-k))
      using 1
  field_simp
  ring

theorem moment_eq (hu : l ≤ u) (h : c*n-k ≠ 0)
    (hs : ∀ y ∈ Icc l u, -|t-y| = c*(y-t)) :
    (∫ y in l..u, Real.exp (-k*y)*decay (t-y)^n) =
      (Real.exp (-k*u)*decay (t-u)^n - Real.exp (-k*l)*decay (t-l)^n)/(c*n-k) := by
  have i : Continuous (expo k c t n) := by unfold expo;fun_prop
  have he : (∫ y in l..u, Real.exp (-k*y)*decay (t-y)^n) = ∫ y in l..u, expo k c t n y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro y hy
    dsimp only
    rw [expo,decay,hs y hy]
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d_expo k c t n x h) (i.intervalIntegrable _ _),← sub_div,expo,expo,decay,decay,
    hs _ (right_mem_Icc.mpr hu),hs _ (left_mem_Icc.mpr hu)]

def Side (l u t : ℝ) := 0 ≤ l ∧ l ≤ u ∧ (u ≤ t ∨ t ≤ l)

theorem before (ht : u ≤ t) (y : ℝ) (hy : y ∈ Icc l u) :
    -|t-y| = 1*(y-t) := by rw [abs_of_nonneg (sub_nonneg.mpr (hy.2.trans ht))];ring

theorem beyond (ht : t ≤ l) (y : ℝ) (hy : y ∈ Icc l u) :
    -|t-y| = -1*(y-t) := by rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hy.1))];ring

theorem moment_mem (h : Side l u t) (hn : 0 < n) :
    moment l u t n ∈ Icc 0 (1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have i : Continuous (fun y => decay (t-y)^n) := by unfold decay;fun_prop
  have j : Continuous (fun y => Real.exp (-(0:ℝ)*y)*decay (t-y)^n) :=
    (by unfold decay;fun_prop)
  have h0 (v : ℝ) : decay v ^ n ∈ Icc 0 1 :=
    ⟨pow_nonneg (Real.exp_pos _).le _,pow_le_one₀ (Real.exp_pos _).le (decay_le _)⟩
  constructor
  · exact intervalIntegral.integral_nonneg h.2.1 (fun y _ =>
      mul_nonneg (Vertical.wpos _ _).le (h0 _).1)
  apply (intervalIntegral.integral_mono_on h.2.1 (mass_int i _ _)
    (j.intervalIntegrable _ _) (fun y hy => mul_le_mul_of_nonneg_right
      (by simpa using weight_le 5 (h.1.trans hy.1) : weight 5 y ≤ Real.exp (-(0:ℝ)*y)) (h0 _).1)).trans
  rcases h.2.2 with ht|ht
  · rw [moment_eq h.2.1 (by simpa using hn'.ne') (before ht)]
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero]
    exact div_le_div_of_nonneg_right ((sub_le_self _ (h0 _).1).trans (h0 _).2) hn'.le
  rw [moment_eq h.2.1 (by simpa using hn'.ne') (beyond ht)]
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero,neg_mul,div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right ((sub_le_self _ (h0 _).1).trans (h0 _).2) hn'.le

end
end VortexM2.Five
