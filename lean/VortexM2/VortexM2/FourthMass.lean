import VortexM2.FiveMoment

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

def mass (l u : ℝ) (f : ℝ → ℝ) := ∫ y in l..u, weight 4 y * f y
def correction (l u t x z : ℝ) := mass l u (fun y => corr x z (t-y))
def moment (l u t : ℝ) (n : ℕ) := mass l u (fun y => decay (t-y)^n)

theorem mass_int {f : ℝ → ℝ} (hf : Continuous f) (l u : ℝ) :
    IntervalIntegrable (fun y => weight 4 y * f y) volume l u :=
  ((weight_cont _).mul hf).intervalIntegrable _ _

theorem correction_sum (hl : 0 ≤ l) (hu : l ≤ u) (t x z : ℝ) :
    HasSum (fun n => freq n x z * moment l u t n) (correction l u t x z) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n y => freq n x z * (weight 4 y * decay (t-y)^n))
    (a := l) (b := u) (μ := volume) (fun n _ => 2/(n:ℝ)^2)
    (fun n => (show Continuous (fun y => freq n x z * (weight 4 y * decay (t-y)^n)) by
      unfold decay weight;fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun y hy => by
      rw [uIoc_of_le hu] at hy
      dsimp only
      rw [mul_left_comm,norm_mul,Real.norm_eq_abs,abs_of_pos (Vertical.wpos _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le 4 (hl.trans hy.1.le))).trans
        (Five.freq_bound _ _ _ _)))
    (ae_of_all _ (fun _ _ => Five.bound_sum)) (continuous_const.intervalIntegrable _ _)
    (f := fun y => weight 4 y * corr x z (t-y)) (ae_of_all _ (fun y _ => by
      simpa only [mul_left_comm (weight 4 y)] using (Five.corr_sum x z (t-y)).mul_left (weight 4 y)))
  simp_rw [intervalIntegral.integral_const_mul] at h
  exact h

theorem moment_mem (h : Side l u t) (hn : 0 < n) :
    moment l u t n ∈ Icc 0 (1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have i : Continuous (fun y => decay (t-y)^n) := by unfold decay;fun_prop
  have j : Continuous (fun y => Real.exp (-(0:ℝ)*y)*decay (t-y)^n) :=
    (by unfold decay;fun_prop)
  have h0 (v : ℝ) : decay v ^ n ∈ Icc 0 1 :=
    ⟨pow_nonneg (Real.exp_pos _).le _,pow_le_one₀ (Real.exp_pos _).le (Five.decay_le _)⟩
  constructor
  · exact intervalIntegral.integral_nonneg h.2.1 (fun y _ =>
      mul_nonneg (Vertical.wpos _ _).le (h0 _).1)
  apply (intervalIntegral.integral_mono_on h.2.1 (mass_int i _ _)
    (j.intervalIntegrable _ _) (fun y hy => mul_le_mul_of_nonneg_right
      (by simpa using weight_le 4 (h.1.trans hy.1) : weight 4 y ≤ Real.exp (-(0:ℝ)*y)) (h0 _).1)).trans
  rcases h.2.2 with ht|ht
  · rw [Five.moment_eq h.2.1 (by simpa using hn'.ne') (Five.before ht)]
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero]
    exact div_le_div_of_nonneg_right ((sub_le_self _ (h0 _).1).trans (h0 _).2) hn'.le
  rw [Five.moment_eq h.2.1 (by simpa using hn'.ne') (Five.beyond ht)]
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero,neg_mul,div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right ((sub_le_self _ (h0 _).1).trans (h0 _).2) hn'.le

end
end VortexM2.Fourth
