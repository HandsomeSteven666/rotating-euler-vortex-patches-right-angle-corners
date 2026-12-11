import VortexM2.Gauss32ErrorInterface

open Set MeasureTheory
namespace VortexM2

noncomputable def ellipseCoeff (F : ℂ→ℂ) (ρ : ℝ) (k : ℕ) : ℂ :=
  ((1/(2*Real.pi*ρ^k):ℝ):ℂ) *
    ∫ θ in (0:ℝ)..2*Real.pi,
      F ((((ρ:ℂ)*polarUnit θ)+((ρ:ℂ)*polarUnit θ)⁻¹)/2) * polarUnit (-(k:ℝ)*θ)

theorem ellipseCoeff_norm_bound {F : ℂ→ℂ} {ρ M : ℝ} (hρ : 0<ρ) (k : ℕ)
    (hM : ∀ θ∈Icc (0:ℝ) (2*Real.pi),
      ‖F ((((ρ:ℂ)*polarUnit θ)+((ρ:ℂ)*polarUnit θ)⁻¹)/2)‖≤M) :
    ‖ellipseCoeff F ρ k‖ ≤ M/ρ^k := by
  have hi : ‖∫ θ in (0:ℝ)..2*Real.pi,
      F ((((ρ:ℂ)*polarUnit θ)+((ρ:ℂ)*polarUnit θ)⁻¹)/2) * polarUnit (-(k:ℝ)*θ)‖ ≤
      M*(2*Real.pi) := by
    rw [show M*(2*Real.pi)=M*|2*Real.pi-0| by simp [abs_of_pos Real.two_pi_pos]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_mul,polarUnit_norm,mul_one]
    exact hM θ ⟨hθ.1.le,hθ.2⟩
  unfold ellipseCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  field_simp [Real.pi_ne_zero,hρ.ne']; ring

#print axioms ellipseCoeff_norm_bound
end VortexM2
