import VortexM2.MarginMerge

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

def Regular (m : ℕ) (F : ℝ → ℝ) := ∀ t ∈ Ioc 0 Real.pi, t * total m F t ≠ 0

variable (p : Factors r) (P : Fin r → ℝ → ℝ)

theorem common (h : Regular m F) (i : Fin r)
    (hv : ∀ t, p.v i t = P i t * (t * total m F t))
    (hb : ∀ s ∈ Icc 0 Real.pi, Integrable (base m F (P i) s) phaseMeasure)
    (hi : Integrable (Rank.product (physical m F) (p.v i)) (phaseMeasure.prod phaseMeasure)) :
    ∀ᵐ s ∂phaseMeasure, p.coeff (physical m F) i s = mixed m F (P i) s := by
  filter_upwards [hi.prod_left_ae,Sector.regular_ae 0] with s ht hs
  have he : ∀ᵐ t ∂phaseMeasure, integralTerm m F (P i) s t =
      base m F (P i) s t + Rank.product (physical m F) (p.v i) (t,s) := by
    filter_upwards [Sector.regular_ae 0] with t hu
    exact integral_eq hv hu.1 (h _ hu.1) s
  have ha : (∫ t, base m F (P i) s t ∂phaseMeasure) = p.v i s := by
    unfold base
    rw [integral_const_mul,hv,mul_assoc]
    rfl
  rw [mixed,integral_congr_ae he,integral_add (hb s ⟨hs.1.1.le,hs.1.2⟩) ht,ha]
  rfl

def residual (m : ℕ) (F : ℝ → ℝ) (x : PhaseInterval) (s : ℝ) :=
  s * Low.density m F x s -
    (x.val * total m F x) * ∑ i, (p.u i).1 x * mixed m F (P i) s

theorem scale_error (h : Regular m F)
    (hc : ∀ i, ∀ᵐ s ∂phaseMeasure, p.coeff (physical m F) i s = mixed m F (P i) s)
    (x : PhaseInterval) (hp : 0 < (x:ℝ)) :
    ∀ᵐ s ∂phaseMeasure, - (x.val * total m F x) * p.error (physical m F) x s =
      residual p P m F x s := by
  filter_upwards [ae_all_iff.mpr hc] with s hs
  rw [Factors.error,residual,physical]
  simp_rw [hs]
  rw [mul_add,← mul_assoc,neg_mul_neg,mul_inv_cancel₀ (h x ⟨hp,x.2.2⟩),one_mul,neg_mul,sub_eq_add_neg]

end
end VortexM2.Margin
