import VortexM2.WingDistance

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

theorem tail (h : ‖z‖ ≤ 1/4) (he : ‖z‖ ≤ w) (n : ℕ) :
    ‖Complex.log (1+z)-Complex.logTaylor (n+2) z‖ ≤ ‖z‖^2*w^n := by
  have hw := (norm_nonneg z).trans he
  have ha : 1/2 ≤ 1-‖z‖ := by linarith only [h]
  have hb := one_div_le_one_div_of_le (by norm_num) ha
  rw [one_div] at hb
  norm_num at hb
  refine (Complex.norm_log_sub_logTaylor_le (n+1) (z:=z) (by linarith only [h])).trans ?_
  rw [div_le_iff₀ (by positivity),show n+1+1 = 2+n by omega,pow_add]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) he n) (sq_nonneg _))
    (by push_cast;linarith only [hb,Nat.cast_nonneg (α:=ℝ) n]) (by positivity) (by positivity)

theorem power_error (hc : ‖c‖ = 1) (he : c.re ≤ 1/2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : ‖1-u‖ ≤ 3*d) (hv : ‖u‖ ≤ 1) (hd : d ≤ 1/16) (n : ℕ) :
    ‖piece u c r-series n u c r‖ ≤ 32*d^2*(4*d)^n := by
  obtain ⟨hs,hl⟩ := small hc he hu hr.1 hd
  have hp : 0 ≤ d := by linarith only [hu,norm_nonneg (1-u)]
  have ht : ‖(r:ℂ)^2-(u*c)^2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact (add_le_add (pow_le_one₀ hr.1 hr.2) (pow_le_one₀ (norm_nonneg _) hv)).trans
      (by norm_num)
  rw [remove hs n,norm_mul]
  refine (mul_le_mul ht (tail hs.size hl n) (norm_nonneg _) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hl 2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)) (by positivity)

theorem omission (hc : ‖c‖ = 1) (he : c.re ≤ 1/2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : ‖1-u‖ ≤ 3*d) (hv : ‖u‖ ≤ 1) (hd : d ≤ 1/16) :
    ‖piece u c r‖ ≤ 56*d^2 := by
  have hp : 0 ≤ d := by linarith only [hu,norm_nonneg (1-u)]
  have hl := (small hc he hu hr.1 hd).2
  have hs : ‖1-u^2‖ ≤ 6*d := by
    rw [show 1-u^2 = (1-u)*(1+u) by ring,norm_mul]
    have h1 := norm_add_le 1 u
    rw [norm_one] at h1
    exact (mul_le_mul hu (show ‖1+u‖ ≤ 2 by linarith only [h1,hv])
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h0 : ‖series 0 u c r‖ ≤ 24*d^2 := by
    have hlog (x : ℂ) : Complex.logTaylor 2 x = x := by
      norm_num [Complex.logTaylor,Finset.sum_range_succ]
    simp only [series,zero_add,hlog,sub_self,mul_zero,norm_mul,norm_pow,hc,one_pow,mul_one]
    exact (mul_le_mul hs hl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hb := power_error hc he hr hu hv hd 0
  have ht := norm_sub_le_norm_sub_add_norm_sub (piece u c r) (series 0 u c r) 0
  rw [sub_zero,sub_zero] at ht
  linarith only [h0,hb,ht]

end
end VortexM2.Wing
