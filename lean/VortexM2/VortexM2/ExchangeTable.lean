import VortexM2.ExchangeKernel

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

variable {R : ℝ → ℝ → ℝ → Prop}

def line (u v : ℝ) (x : ℝ) := u+v*x
def amount (u v a b : ℝ) := (b-a)*(u+v*(a+b)/2)

/-- A partition with affine lower and upper estimates on each leaf. -/
inductive Table (R : ℝ → ℝ → ℝ → Prop) : ℝ → ℝ → ℝ → ℝ → Prop where
  | leaf {a b u v y z : ℝ} (hab : a ≤ b)
      (h : ∀ t ∈ Ioc a b, R t (line u v t) (line y z t)) :
      Table R a b (amount u v a b) (amount y z a b)
  | join {a b x l k w h : ℝ} (hx : x ∈ Icc a b)
      (left : Table R a x l k) (right : Table R x b w h) : Table R a b (l+w) (k+h)

theorem line_integral (u v a b : ℝ) (hab : a ≤ b) :
    Integrable (line u v) (volume.restrict (Ioc a b)) ∧
    (∫ t in Ioc a b, line u v t) = amount u v a b := by
  have hf : Continuous (line u v) := continuous_const.add (continuous_const.mul continuous_id')
  have hi := hf.intervalIntegrable (μ:=volume) a b
  let G (x : ℝ) := u*x+v*x^2/2
  have hp (x : ℝ) : HasDerivAt G (line u v x) x := by
    unfold G line
    convert (((hasDerivAt_id' x).const_mul u).add (((hasDerivAt_pow 2 x).const_mul v).div_const 2))
      using 1
    norm_num
    ring
  refine ⟨hi.1,?_⟩
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t) hi]
  unfold G amount
  ring

theorem trap {μ : Measure ℝ} (hf : AEStronglyMeasurable F μ) (hl : Integrable C μ)
    (hu : Integrable D μ) (h : ∀ᵐ t ∂μ, F t ∈ Icc (C t) (D t)) :
    Integrable F μ ∧ (∫ t, F t ∂μ) ∈ Icc (∫ t, C t ∂μ) (∫ t, D t ∂μ) := by
  have hi : Integrable F μ := by
    refine (hl.abs.add hu.abs).mono' hf ?_
    filter_upwards [h] with t ht
    simp only [Real.norm_eq_abs,Pi.add_apply]
    exact abs_le.mpr ⟨by linarith only [neg_le_abs (C t),abs_nonneg (D t),ht.1],
      by linarith only [le_abs_self (D t),abs_nonneg (C t),ht.2]⟩
  exact ⟨hi,integral_mono_ae hl hi (h.mono fun _ ht => ht.1),
    integral_mono_ae hi hu (h.mono fun _ ht => ht.2)⟩

end
end VortexM2.Exchange
