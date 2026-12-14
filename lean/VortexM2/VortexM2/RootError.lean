import VortexM2.RootInterpolation

namespace VortexM2.RootGrid
open Set Finset
noncomputable section

theorem interp_smul (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    interp n (fun y => a*f y) x = a * interp n f x := by
  unfold interp
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold coeff
  simp_rw [mul_assoc a, ← Finset.mul_sum]
  ring

theorem interp_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ y ∈ Icc (-1:ℝ) 1, HasSum (fun m => a m * chebEval m y) (f y))
    (n : ℕ) (x : ℝ) :
    HasSum (fun m => a m * interp n (chebEval m) x) (interp n f x) := by
  have ck (k : ℕ) : HasSum (fun m => coeff n (fun y => a m * chebEval m y) k) (coeff n f k) := by
    have h := hasSum_sum (s := range n) (f := fun j m =>
        a m * chebEval m (node n j) * chebEval k (node n j))
      (a := fun j => f (node n j) * chebEval k (node n j))
      (fun j _ => (hs _ (node_mem n j)).mul_right _)
    exact h.mul_left _
  have h := hasSum_sum (s := range n)
    (f := fun k m => coeff n (fun y => a m * chebEval m y) k * chebEval k x)
    (a := fun k => coeff n f k * chebEval k x) (fun k _ => (ck k).mul_right _)
  exact h.congr_fun fun m => (interp_smul n (a m) (chebEval m) x).symm

/-- Analytic work can be separated from the discrete cosine transform.
Only a geometric majorant on the discarded modes is needed. -/
theorem series_error {a : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ} {x M r : ℝ}
    (hn : 0 < n) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : ∀ y ∈ Icc (-1:ℝ) 1, HasSum (fun m => a m * chebEval m y) (f y))
    (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ k ≥ n, |a k| ≤ 2*M*r^k) :
    |f x - interp n f x| ≤ 4*M*r^n*(1-r)⁻¹ := by
  let u (k : ℕ) := a k * chebEval k x - a k * interp n (chebEval k) x
  have h := (hs x hx).sub (interp_series hs n x)
  have hz : ∑ k ∈ range n, u k = 0 := by
    apply sum_eq_zero
    intro k hk
    dsimp only [u]
    rw [exact_low (mem_range.mp hk),sub_self]
  have ht : HasSum (fun k => u (k+n)) (f x - interp n f x) := by
    rw [hasSum_nat_add_iff (f := u),hz,add_zero]
    exact h
  rw [← Real.norm_eq_abs]
  refine ht.norm_le_of_bounded ((hasSum_geometric_of_lt_one hr hr1).mul_left (4*M*r^n)) ?_
  intro k
  dsimp only [u]
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hb : |chebEval (k+n) x - interp n (chebEval (k+n)) x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (chebEval_abs_le_one _ hx.1 hx.2)
      (alias_bound hn hx _)).trans_eq (by norm_num))
  exact (mul_le_mul (ha _ (by omega)) hb (abs_nonneg _) ((abs_nonneg _).trans
    (ha (k+n) (by omega)))).trans_eq (by rw [pow_add]; ring)

def modes (F : ℂ → ℂ) : ℕ → ℝ
  | 0 => chebRealCoeff F 0
  | k+1 => 2 * chebRealCoeff F (k+1)

theorem analytic_series {F : ℂ → ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z ∈ unitAnnulus, ‖joukowskiPull F z‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasSum (fun m => modes F m * chebEval m x) (F (x:ℂ)).re := by
  let b := fun k : ℕ => 2 * chebRealCoeff F (k+1) * chebEval (k+1) x
  have hm : 0 ≤ M := (norm_nonneg _).trans
    (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
  have hg : Summable (fun k : ℕ => 2*M*(1/2:ℝ)^(k+1)) := by
    simpa only [pow_succ,mul_assoc,mul_comm (1/2:ℝ)] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
        (2*M*(1/2))
  have hb : Summable b := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hg
    intro k
    unfold b
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (chebRealCoeff_bound ha hM (k+1))
      (chebEval_abs_le_one (k+1) hx.1 hx.2) (abs_nonneg _) (by positivity)
    linarith only [h]
  have hi := (hasSum_nat_add_iff (f := fun m => modes F m * chebEval m x) 1).mp hb.hasSum
  rw [joukowski_cheb_real_series ha hM hx]
  simp only [Finset.sum_range_one,modes,chebEval,mul_one] at hi
  rw [add_comm]
  exact hi

theorem analytic_error {F : ℂ → ℂ} {M : ℝ} {n : ℕ} {x : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z ∈ unitAnnulus, ‖joukowskiPull F z‖ ≤ M)
    (hn : 0 < n) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(F (x:ℂ)).re - interp n (fun y => (F (y:ℂ)).re) x| ≤ 8*M/2^n := by
  have h := series_error (n := n) (M := M) (f := fun y => (F (y:ℂ)).re)
    hn hx (analytic_series ha hM) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hb : ∀ k ≥ n, |modes F k| ≤ 2*M*(1/2)^k := by
    rintro (_|k) hk
    · omega
    · rw [modes,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (chebRealCoeff_bound ha hM _) (by norm_num)
  exact (h hb).trans_eq (by rw [div_pow,one_pow]; ring)

#print axioms series_error
#print axioms analytic_error
end
end VortexM2.RootGrid
