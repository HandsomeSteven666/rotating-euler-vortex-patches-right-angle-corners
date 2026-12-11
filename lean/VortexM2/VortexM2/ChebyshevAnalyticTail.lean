import VortexM2.PairedLaurentChebyshev

open Set Finset
namespace VortexM2

noncomputable def joukowskiPull (F : ℂ→ℂ) (w : ℂ) : ℂ := F ((w+w⁻¹)/2)

noncomputable def chebRealCoeff (F : ℂ→ℂ) (n : ℕ) : ℝ :=
  (annularCoeff (joukowskiPull F) 1 (n:ℤ)).re

theorem chebRealCoeff_bound {F : ℂ→ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M) (n : ℕ) :
    |chebRealCoeff F n|≤M*(1/2:ℝ)^n :=
  (Complex.abs_re_le_norm _).trans (by simpa using annularCoeff_geometric ha hM (n:ℤ))

theorem joukowski_cheb_real_series {F : ℂ→ℂ} {M x : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M)
    (hx : x∈Icc (-1:ℝ) 1) :
    (F (x:ℂ)).re = chebRealCoeff F 0 +
      ∑' n : ℕ, 2*chebRealCoeff F (n+1)*chebEval (n+1) x := by
  let H := joukowskiPull F
  let θ := Real.arccos x
  let w := circleMap 0 1 θ
  let a := fun k : ℤ => annularCoeff H 1 k*w^k
  have hw' : (w+w⁻¹)/2 = (x:ℂ) := by
    have hh := circleMap_unit_pow_add_inv 1 θ
    simp only [Nat.cast_one,zpow_one,zpow_neg_one,chebEval] at hh
    rw [show Real.cos θ=x from Real.cos_arccos hx.1 hx.2] at hh
    change w+w⁻¹=2*(x:ℂ) at hh
    rw [hh]
    ring
  have hsum := unitCircle_laurent_expansion ha hM θ
  change HasSum a (H w) at hsum
  have Heven (v : ℂ) (_ : v≠0) : H v⁻¹=H v := by
    unfold H joukowskiPull
    rw [inv_inv,add_comm]
  have hpair (n : ℕ) : a ((n+1:ℕ):ℤ)+a (Int.negSucc n) =
      2*annularCoeff H 1 ((n+1:ℕ):ℤ)*(chebEval (n+1) x:ℂ) := by
    dsimp only [a]
    rw [show Int.negSucc n=-((n+1:ℕ):ℤ) by omega,annularCoeff_even Heven,←mul_add]
    have hh := circleMap_unit_pow_add_inv (n+1) θ
    rw [show Real.cos θ=x from Real.cos_arccos hx.1 hx.2] at hh
    change w^((n+1:ℕ):ℤ)+w^(-((n+1:ℕ):ℤ))=2*(chebEval (n+1) x:ℂ) at hh
    rw [hh]
    ring
  have hh := hsum.tsum_eq
  rw [laurent_paired_sum hsum.summable] at hh
  simp_rw [hpair] at hh
  change _ = F ((w+w⁻¹)/2) at hh
  rw [hw'] at hh
  have hnat : Summable (fun n : ℕ => 2*annularCoeff H 1 ((n+1:ℕ):ℤ)*(chebEval (n+1) x:ℂ)) := by
    apply Summable.of_norm
    have hm : 0≤M := (norm_nonneg _).trans
      (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
    have hgeom : Summable (fun n : ℕ => (2*M)*(1/2:ℝ)^(n+1)) := by
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (2*M*(1/2))
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgeom
    intro n
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    have h1 := chebEval_abs_le_one (n+1) hx.1 hx.2
    have h2 := annularCoeff_geometric ha hM ((n+1:ℕ):ℤ)
    have h3 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity : 0≤M*(1/2:ℝ)^(n+1))
    have h4 : ‖annularCoeff H 1 ((n+1:ℕ):ℤ)‖*|chebEval (n+1) x| ≤ M*(1/2:ℝ)^(n+1) := by
      simpa using h3
    linarith only [h4]
  have hr := congrArg Complex.re hh.symm
  rw [Complex.add_re] at hr
  have hsumRe := Complex.reCLM.map_tsum hnat
  simp only [Complex.reCLM_apply] at hsumRe
  rw [hsumRe] at hr
  simp [a,H,chebRealCoeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at hr
  exact hr

#print axioms joukowski_cheb_real_series
end VortexM2
