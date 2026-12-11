import VortexM2.ComplexCenterZBounds

namespace VortexM2

theorem complexChebEval_two_roots {z u v : ℂ} (huv : u*v=1) (hsum : u+v=2*z) (n : ℕ) :
    complexChebEval n z = (u^n+v^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [complexChebEval]
  | one =>
    simp only [complexChebEval,pow_one]
    rw [hsum]
    ring
  | more n h0 h1 =>
    simp only [complexChebEval,h0,h1]
    rw [←hsum]
    calc
      _ = ((u^(n+2)+v^(n+2))+(u*v-1)*(u^n+v^n))/2 := by
        simp only [pow_succ]
        ring
      _ = _ := by rw [huv]; ring

theorem norm_pow_difference_le {u v : ℂ} {K : ℝ} (hK : 1≤K)
    (hu : ‖u‖≤K) (hv : ‖v‖≤K) (n : ℕ) :
    ‖u^n-v^n‖≤(n:ℝ)*K^n*‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n hn =>
    have hpow : ‖u‖^n ≤ K^n := pow_le_pow_left₀ (norm_nonneg _) hu _
    have hx : u^(n+1)-v^(n+1) = u^n*(u-v)+(u^n-v^n)*v := by simp only [pow_succ]; ring
    rw [hx]
    calc
      _ ≤ ‖u^n*(u-v)‖+‖(u^n-v^n)*v‖ := norm_add_le _ _
      _ ≤ K^n*‖u-v‖+((n:ℝ)*K^n*‖u-v‖)*K := by
        rw [norm_mul,norm_mul,norm_pow]
        exact add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
          (mul_le_mul hn hv (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hK (show 0≤K^n*‖u-v‖ by positivity)
        push_cast
        rw [pow_succ]
        nlinarith only [h]

theorem exists_complex_sqrt_re_nonneg (z : ℂ) : ∃ v : ℂ, v^2=z ∧ 0≤v.re := by
  let v := z^((1/2:ℂ))
  have h : v^2=z := by
    change (z^(1/2:ℂ))^2=z
    rw [← Complex.cpow_mul_nat]
    norm_num [Complex.cpow_one]
  by_cases hr : 0≤v.re
  · exact ⟨v,h,hr⟩
  · exact ⟨-v,by simpa using h,by simpa only [Complex.neg_re,neg_nonneg] using (le_of_not_ge hr)⟩

theorem complexCheb_regular_roots {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/1000) :
    ∃ u v u₀ v₀ : ℂ, u*v=1 ∧ u+v=2*z ∧ u₀*v₀=1 ∧ u₀+v₀=2*(x:ℂ) ∧
      ‖u₀‖=1 ∧ ‖v₀‖=1 ∧ ‖u-u₀‖≤6*‖z-(x:ℂ)‖ ∧ ‖v-v₀‖≤6*‖z-(x:ℂ)‖ := by
  let b := Real.sqrt (1-x^2)
  have hx2 : x^2≤(9/10:ℝ)^2 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    simpa [sq_abs,pow_two] using h
  have hb : b^2=1-x^2 := Real.sq_sqrt (by linarith)
  have hb₀ : 0≤b := Real.sqrt_nonneg _
  have hbL : (2/5:ℝ)≤b := by nlinarith [sq_nonneg (b-2/5)]
  obtain ⟨c,hc,hcr⟩ := exists_complex_sqrt_re_nonneg (1-z^2)
  let u := z+Complex.I*c
  let v := z-Complex.I*c
  let u₀ := (x:ℂ)+Complex.I*(b:ℂ)
  let v₀ := (x:ℂ)-Complex.I*(b:ℂ)
  have hbc : (b:ℂ)^2=1-(x:ℂ)^2 := by exact_mod_cast hb
  have hA : u*v=1 := by dsimp [u,v]; calc
      _ = z^2+c^2 := by linear_combination (-(c^2))*Complex.I_sq
      _ = _ := by rw [hc]; ring
  have hA₀ : u₀*v₀=1 := by dsimp [u₀,v₀]; calc
      _ = (x:ℂ)^2+(b:ℂ)^2 := by linear_combination (-((b:ℂ)^2))*Complex.I_sq
      _ = _ := by rw [hbc]; ring
  have hu₀ : ‖u₀‖=1 := by
    have hh : ‖u₀‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [u₀,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two] at hb ⊢
      linarith
    nlinarith [norm_nonneg u₀,sq_nonneg (‖u₀‖-1)]
  have hv₀ : ‖v₀‖=1 := by have h := congrArg norm hA₀; simpa [norm_mul,hu₀] using h
  have hden : (2/5:ℝ)≤‖c+(b:ℂ)‖ := by
    have h := Complex.abs_re_le_norm (c+(b:ℂ))
    rw [Complex.add_re,Complex.ofReal_re,abs_of_nonneg (add_nonneg hcr hb₀)] at h
    linarith
  have hy : ‖z+(x:ℂ)‖≤2 := by
    have he : z+(x:ℂ)=(z-(x:ℂ))+2*(x:ℂ) := by ring
    rw [he]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
      linarith)
  have hdiff : ‖c-(b:ℂ)‖≤5*‖z-(x:ℂ)‖ := by
    have hh : (c-(b:ℂ))*(c+(b:ℂ)) = -(z-(x:ℂ))*(z+(x:ℂ)) := by
      calc
        _ = c^2-(b:ℂ)^2 := by ring
        _ = _ := by rw [hc,hbc]; ring
    have h := congrArg norm hh
    simp only [norm_mul,norm_neg] at h
    have hlo := mul_le_mul_of_nonneg_left hden (norm_nonneg (c-(b:ℂ)))
    have hhi := mul_le_mul_of_nonneg_left hy (norm_nonneg (z-(x:ℂ)))
    linarith
  have hu : ‖u-u₀‖≤6*‖z-(x:ℂ)‖ := by
    have he : u-u₀=(z-(x:ℂ))+Complex.I*(c-(b:ℂ)) := by unfold u u₀; ring
    rw [he]
    exact (norm_add_le _ _).trans (by rw [norm_mul,Complex.norm_I,one_mul]; linarith)
  have hv : ‖v-v₀‖≤6*‖z-(x:ℂ)‖ := by
    have he : v-v₀=(z-(x:ℂ))-Complex.I*(c-(b:ℂ)) := by unfold v v₀; ring
    rw [he]
    exact (norm_sub_le _ _).trans (by rw [norm_mul,Complex.norm_I,one_mul]; linarith)
  exact ⟨u,v,u₀,v₀,hA,by unfold u v; ring,hA₀,by unfold u₀ v₀; ring,hu₀,hv₀,hu,hv⟩

#print axioms complexCheb_regular_roots
end VortexM2
