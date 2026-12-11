import VortexM2.ComplexChebBounded

open Finset
namespace VortexM2

theorem complexCheb_wide_roots {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/60) :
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

theorem complexCheb_wide_bound {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/60) (n : ℕ) :
    ‖complexChebEval n z‖≤(11/10:ℝ)^n ∧
      ‖complexChebEval n z-complexChebEval n (x:ℂ)‖≤
        6*‖z-(x:ℂ)‖*((n:ℝ)*(11/10:ℝ)^n) := by
  obtain ⟨u,v,u₀,v₀,hA,hS,hA₀,hS₀,hu₀,hv₀,hu,hv⟩ := complexCheb_wide_roots hx hz
  have huK : ‖u‖≤(11/10:ℝ) := by
    calc
      _ = ‖u-u₀+u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-u₀‖+‖u₀‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hvK : ‖v‖≤(11/10:ℝ) := by
    calc
      _ = ‖v-v₀+v₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v-v₀‖+‖v₀‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  constructor
  · rw [complexChebEval_two_roots hA hS,norm_div,Complex.norm_ofNat]
    have huP := pow_le_pow_left₀ (norm_nonneg u) huK n
    have hvP := pow_le_pow_left₀ (norm_nonneg v) hvK n
    have h := norm_add_le (u^n) (v^n)
    rw [norm_pow,norm_pow] at h
    linarith
  · rw [complexChebEval_two_roots hA hS,complexChebEval_two_roots hA₀ hS₀,←sub_div]
    rw [show u^n+v^n-(u₀^n+v₀^n)=(u^n-u₀^n)+(v^n-v₀^n) by ring,
      norm_div,Complex.norm_ofNat]
    have huP := norm_pow_difference_le (by norm_num) huK (by rw [hu₀]; norm_num) n
    have hvP := norm_pow_difference_le (by norm_num) hvK (by rw [hv₀]; norm_num) n
    have hA := mul_le_mul_of_nonneg_left hu (by positivity : 0≤(n:ℝ)*(11/10:ℝ)^n)
    have hB := mul_le_mul_of_nonneg_left hv (by positivity : 0≤(n:ℝ)*(11/10:ℝ)^n)
    have hh := norm_add_le (u^n-u₀^n) (v^n-v₀^n)
    nlinarith only [huP.trans hA,hvP.trans hB,hh]

def chebWideWeight (n : ℕ) : ℚ := |newCoefficients.getD n 0| *(11/10:ℚ)^n

theorem chebWideWeight_cap : (Finset.range 96).sum chebWideWeight≤3 := by decide +kernel
theorem chebWideSlope_cap : (Finset.range 96).sum (fun n => (n:ℚ)*chebWideWeight n)≤4 := by decide +kernel

theorem complexCenterPoly_wide_close {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/60) :
    let P := fun w : ℂ => (Finset.range 96).sum
        (fun n => ((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n w)
    ‖P z‖≤3 ∧ ‖P z-P (x:ℂ)‖≤24*‖z-(x:ℂ)‖ := by
  intro P
  have hC : (Finset.range 96).sum (fun n => (chebWideWeight n:ℝ))≤3 := by
    exact_mod_cast chebWideWeight_cap
  have hD : (Finset.range 96).sum (fun n => (n:ℝ)*(chebWideWeight n:ℝ))≤4 := by
    exact_mod_cast chebWideSlope_cap
  have hWeight (n : ℕ) : (chebWideWeight n:ℝ) =
      |(newCoefficients.getD n 0:ℝ)| *(11/10:ℝ)^n := by
    unfold chebWideWeight
    push_cast
    rfl
  constructor
  · unfold P
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => ?_)).trans hC)
    rw [hWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (complexCheb_wide_bound hx hz n).1 (abs_nonneg _)
  · unfold P
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n∈Finset.range 96,
        ‖((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n z -
          ((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n (x:ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n∈Finset.range 96, (6*‖z-(x:ℂ)‖)*((n:ℝ)*(chebWideWeight n:ℝ)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,hWeight]
        have h := mul_le_mul_of_nonneg_left (complexCheb_wide_bound hx hz n).2
          (abs_nonneg (newCoefficients.getD n 0:ℝ))
        exact h.trans_eq (by ring)
      _ ≤ _ := by
        rw [←mul_sum]
        linarith [mul_le_mul_of_nonneg_left hD (show 0≤6*‖z-(x:ℂ)‖ by positivity)]


#print axioms complexCenterPoly_wide_close
end VortexM2
