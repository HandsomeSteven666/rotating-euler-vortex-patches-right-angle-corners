import VortexM2.MarginMoment

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

theorem defect (p : Factors r) (P : Fin r → ℝ → ℝ)
    (h : Regular m F) (hf : Measurable F) (hi : Valid (physical m F))
    (hv : ∀ i t, p.v i t = P i t * (t * total m F t))
    (hb : ∀ i s, s ∈ Icc 0 Real.pi → Integrable (base m F (P i) s) phaseMeasure)
    (he : ∀ f x, (T f).1 x = pair (physical m F x) f)
    (hz : 0 ≤ Z) (hd : ∀ x : PhaseInterval, 0 < x.val →
      (∫ s, |residual p P m F x s| ∂phaseMeasure) ≤ |x.val * total m F x| * Z) :
    ‖identity - (Gram.V p).comp (identity + T)‖ ≤ Z := by
  have hj := Rank.joint_physical m hf
  have hc := fun i => common p P h i (hv i) (hb i)
    (Rank.prod_int hj hi (dual_mass hi he) (p.iv i))
  apply Gram.defect p hj hi he
  intro x
  rcases x.2.1.eq_or_lt with hx|hp
  · have hx' : x = zeroPhase := Subtype.ext hx.symm
    have hu (i : Fin r) : (p.u i).1 zeroPhase = 0 := (p.u i).2
    simpa only [hx',Factors.error,physical_zero,hu,zero_mul,Finset.sum_const_zero,
      add_zero,abs_zero,integral_zero] using hz
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (h x ⟨hp,x.2.2⟩))
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hd x hp)
  filter_upwards [scale_error p P h hc x hp] with s hs
  rw [← hs,abs_mul (-(x.val * total m F x)),abs_neg]

end
end VortexM2.Margin
