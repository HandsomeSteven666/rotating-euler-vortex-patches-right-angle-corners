import VortexM2.ComplexChebPair

open Finset
namespace VortexM2

theorem complexCheb_close_bound {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/1000) (n : ℕ) :
    ‖complexChebEval n z‖≤(101/100:ℝ)^n ∧
      ‖complexChebEval n z-complexChebEval n (x:ℂ)‖≤
        6*‖z-(x:ℂ)‖*((n:ℝ)*(101/100:ℝ)^n) := by
  obtain ⟨u,v,u₀,v₀,hA,hS,hA₀,hS₀,hu₀,hv₀,hu,hv⟩ := complexCheb_regular_roots hx hz
  have huK : ‖u‖≤(101/100:ℝ) := by
    calc
      _ = ‖u-u₀+u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-u₀‖+‖u₀‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hvK : ‖v‖≤(101/100:ℝ) := by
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
    have hA := mul_le_mul_of_nonneg_left hu (by positivity : 0≤(n:ℝ)*(101/100:ℝ)^n)
    have hB := mul_le_mul_of_nonneg_left hv (by positivity : 0≤(n:ℝ)*(101/100:ℝ)^n)
    have hh := norm_add_le (u^n-u₀^n) (v^n-v₀^n)
    nlinarith only [huP.trans hA,hvP.trans hB,hh]

def chebComplexWeight (n : ℕ) : ℚ := |newCoefficients.getD n 0| *(101/100:ℚ)^n

theorem chebComplexWeight_cap : (Finset.range 96).sum chebComplexWeight≤3 := by decide +kernel
theorem chebComplexSlope_cap : (Finset.range 96).sum (fun n => (n:ℚ)*chebComplexWeight n)≤3 := by decide +kernel

theorem complexCenterPoly_regular_close {x : ℝ} {z : ℂ}
    (hx : |x|≤9/10) (hz : ‖z-(x:ℂ)‖≤1/1000) :
    let P := fun w : ℂ => (Finset.range 96).sum
        (fun n => ((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n w)
    ‖P z‖≤3 ∧ ‖P z-P (x:ℂ)‖≤18*‖z-(x:ℂ)‖ := by
  intro P
  have hC : (Finset.range 96).sum (fun n => (chebComplexWeight n:ℝ))≤3 := by
    exact_mod_cast chebComplexWeight_cap
  have hD : (Finset.range 96).sum (fun n => (n:ℝ)*(chebComplexWeight n:ℝ))≤3 := by
    exact_mod_cast chebComplexSlope_cap
  have hWeight (n : ℕ) : (chebComplexWeight n:ℝ) =
      |(newCoefficients.getD n 0:ℝ)| *(101/100:ℝ)^n := by
    unfold chebComplexWeight
    push_cast
    rfl
  constructor
  · unfold P
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => ?_)).trans hC)
    rw [hWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (complexCheb_close_bound hx hz n).1 (abs_nonneg _)
  · unfold P
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n∈Finset.range 96,
        ‖((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n z -
          ((newCoefficients.getD n 0:ℝ):ℂ)*complexChebEval n (x:ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n∈Finset.range 96, (6*‖z-(x:ℂ)‖)*((n:ℝ)*(chebComplexWeight n:ℝ)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,hWeight]
        have h := mul_le_mul_of_nonneg_left (complexCheb_close_bound hx hz n).2
          (abs_nonneg (newCoefficients.getD n 0:ℝ))
        exact h.trans_eq (by ring)
      _ ≤ _ := by
        rw [←mul_sum]
        linarith [mul_le_mul_of_nonneg_left hD (show 0≤6*‖z-(x:ℂ)‖ by positivity)]

#print axioms complexCenterPoly_regular_close
end VortexM2
