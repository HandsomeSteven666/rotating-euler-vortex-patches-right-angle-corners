import VortexM2.ArchPayments
import VortexM2.EdgeDebit

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem rebate0 (hx : x ∈ Icc 0 1) :
    ded0 x ≤ 2*Real.log (1+x)-Real.log (1+x^2) := by
  have h := Edge.growth (f := ded0) (g := fun z => 2*Real.log (1+z)-Real.log (1+z^2)) hx.1 (by
    intro z hz
    have hp := hz.1
    have h₁ : 0 < 1+z := by positivity
    have h₂ : 0 < 1+z^2 := by positivity
    refine ⟨_,_,slope0 z,((((hasDerivAt_id' z).const_add 1).log h₁.ne').const_mul 2).sub
      (((hasDerivAt_pow 2 z).const_add 1).log h₂.ne'),?_⟩
    norm_num
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [check0 ⟨hz.1,hz.2.trans hx.2⟩])
  simpa [ded0] using h

theorem rebate1 (hx : x ∈ Icc 0 1) :
    ded1 x ≤ 2*Real.log (1+x)+2*x/(1+x)-Real.log (1+Real.exp 2*x^2) := by
  have h := Edge.growth (f := ded1)
    (g := fun z => 2*Real.log (1+z)+2*z/(1+z)-Real.log (1+739/100*z^2)) hx.1 (by
    intro z hz
    have hp := hz.1
    have h₁ : 0 < 1+z := by positivity
    have h₂ : 0 < 1+739/100*z^2 := by positivity
    refine ⟨_,_,slope1 z,(((((hasDerivAt_id' z).const_add 1).log h₁.ne').const_mul 2).add
      (((hasDerivAt_id' z).const_mul 2).div ((hasDerivAt_id' z).const_add 1) h₁.ne')).sub
      ((((hasDerivAt_pow 2 z).const_mul (739/100)).const_add 1).log h₂.ne'),?_⟩
    norm_num
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (check1 ⟨hz.1,hz.2.trans hx.2⟩) h₁.le])
  have he : Real.exp 2 ≤ 739/100 := by
    have hh := exp_bounds (arg := 2) (l := 7) (h := 739/100)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa using hh.2
  apply le_trans _ (sub_le_sub_left (Real.log_le_log (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_right he (sq_nonneg x)) 1)) _)
  simpa [ded1] using h

end
end VortexM2.Arch
