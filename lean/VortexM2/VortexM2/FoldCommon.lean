import VortexM2.FoldProxy
import VortexM2.ClipMixed

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

open Rank Scalar FiniteCert
variable {l : ℕ} {T : Op}

theorem reverse_eq {v : ℝ → ℝ}
    (hv : ∀ t, v t = P t * (t * total m F t)) (ht : t ∈ Ioc 0 Real.pi)
    (hn : t * total m F t ≠ 0) (s δ : ℝ) :
    P t * reduced m F t (width δ t) (width δ t) s =
      -(Rank.product (physical m F) v (t,s)) - drift m F P δ (t,s) := by
  have ht' := clampPhase_at_interval ⟨t,ht.1.le,ht.2⟩
  have heq : Rank.product (physical m F) v (t,s) = -P t * (s * Low.density m F t s) := by
    rw [Rank.product,ht']
    change v t * (- (t*total m F t)⁻¹ * (s * Low.density m F t s)) = _
    rw [hv,← mul_assoc,mul_neg,mul_assoc (P t),mul_inv_cancel₀ hn,mul_one]
  rw [drift_eq,heq,neg_mul,neg_neg]

theorem common (p : Factors l) (Q : Fin l → ℝ → ℝ)
    (h : Margin.Regular m F) (hf : Ridge.Data F) (hi : Valid (physical m F))
    (hv : ∀ i t, p.v i t = Q i t * (t * total m F t))
    (hb : ∀ i s, s ∈ Icc 0 Real.pi → Integrable (Margin.base m F (Q i) s) phaseMeasure)
    (he : ∀ f x, (T f).1 x = pair (physical m F x) f) (i : Fin l) (hp : Size (Q i) a)
    (hδ : 0 < δ) :
    Gap (Margin.mixed m F (Q i)) (approx m F (Q i) δ) (9*δ*a) := by
  have hj := Rank.joint_physical m hf.meas
  have hm := dual_mass hi he
  have ht := Rank.prod_int hj hi hm (p.iv i)
  have hh := Margin.common p Q h i (hv i) (hb i) ht
  refine gap_of_eq hf hp hδ ((p.coeff_int hj hi hm i).congr hh) ?_
  filter_upwards [hh,ht.prod_left_ae,(joint_int m hf hp hδ).prod_left_ae] with s hs h1 h2
  have ha : ∀ᵐ t ∂phaseMeasure, Q i t * reduced m F t (width δ t) (width δ t) s =
      -(Rank.product (physical m F) (p.v i) (t,s)) - drift m F (Q i) δ (t,s) :=
    (Sector.regular_ae 0).mono fun t hu => reverse_eq (hv i) hu.1 (h _ hu.1) s δ
  have hneg : Integrable (fun t => -Rank.product (physical m F) (p.v i) (t,s)) phaseMeasure := h1.neg
  rw [← hs,approx,integral_congr_ae ha,integral_sub hneg h2,integral_neg,Factors.coeff,hv]
  change Q i s * (s*total m F s) +
    (∫ t, Rank.product (physical m F) (p.v i) (t,s) ∂phaseMeasure) - _ = _
  ring

end
end VortexM2.Fold
