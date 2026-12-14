import VortexM2.VerticalTheorem

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
/-- The cap integrand in the height variable, in full-period coordinates.
Here A is the prescribed height factor, not the flux. -/
def B (A M y : ℝ) := M + Real.log (kernelN Real.pi y) -
  Real.log (kernelN 0 (M-y)) - A * kernelU Real.pi y

def slope (A M y : ℝ) := kernelU Real.pi y + kernelU 0 (M-y) - 2 - A / kernelN Real.pi y

theorem Npi (v : ℝ) : 0 < kernelN Real.pi v := by
  rw [kernelN,Real.cos_pi]
  linarith [Real.one_le_cosh v]

theorem Nzero (hy : y < M) : 0 < kernelN 0 (M-y) := kernelN_angle_pos (sub_pos.mpr hy).ne' _

theorem Uy (v : ℝ) : kernelUy Real.pi v = 1 / kernelN Real.pi v := by
  have he : 1-Real.cosh v * Real.cos Real.pi = kernelN Real.pi v := by
    rw [kernelN,Real.cos_pi]; ring
  rw [kernelUy,he]
  have := Npi v
  field_simp
  ring

theorem dB (hy : y < M) (A : ℝ) : HasDerivAt (B A M) (slope A M y) y := by
  have ha := ((Real.hasDerivAt_cosh y).sub_const (Real.cos Real.pi)).log (Npi y).ne'
  have hb := (((Real.hasDerivAt_cosh (M-y)).sub_const (Real.cos 0)).log
    (Nzero hy).ne').comp y ((hasDerivAt_id' y).const_sub M)
  convert (((ha.const_add M).sub hb).sub
    ((kernelU_deriv_source Real.pi y (Npi y).ne').const_mul A)) using 1
  rw [slope,Uy]
  unfold kernelU kernelN
  ring

theorem dslope (hy : y < M) (A : ℝ) : HasDerivAt (slope A M)
    (kernelUy Real.pi y - kernelUy 0 (M-y) + A*Real.sinh y/(kernelN Real.pi y)^2) y := by
  have hn : HasDerivAt (kernelN Real.pi) (Real.sinh y) y :=
    (Real.hasDerivAt_cosh y).sub_const _
  have h := (kernelU_deriv_source 0 (M-y) (Nzero hy).ne').comp y ((hasDerivAt_id' y).const_sub M)
  convert ((((kernelU_deriv_source Real.pi y (Npi y).ne').add h).sub_const 2).sub
    ((hasDerivAt_const y A).div hn (Npi y).ne')) using 1
  ring

theorem convex (hA : 0 ≤ A) (M : ℝ) : ConvexOn ℝ (Ico 0 M) (B A M) := by
  have hm : MonotoneOn (slope A M) (Ico 0 M) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun _ hy => (dslope hy.2 A).continuousAt.continuousWithinAt)
      (fun _ hy => (dslope (interior_subset hy).2 A).hasDerivWithinAt)
    intro v hv
    have hv' : v ∈ Ico 0 M := interior_subset hv
    have hn : kernelUy 0 (M-v) ≤ 0 := by
      rw [kernelUy,Real.cos_zero,mul_one]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.one_le_cosh _)) (sq_nonneg _)
    rw [Uy]
    exact add_nonneg (sub_nonneg.mpr (hn.trans (div_nonneg zero_le_one (Npi _).le)))
      (div_nonneg (mul_nonneg hA (Real.sinh_nonneg_iff.mpr hv'.1)) (sq_nonneg _))
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
    (fun _ hy => (dB hy.2 A).continuousAt.continuousWithinAt)
    (fun _ hy => (dB (interior_subset hy).2 A).differentiableAt.differentiableWithinAt)
  intro u hu v hv huv
  rw [(dB (interior_subset hu).2 A).deriv,(dB (interior_subset hv).2 A).deriv]
  exact hm (interior_subset hu) (interior_subset hv) huv

#print axioms convex

end
end VortexM2.Barrier
