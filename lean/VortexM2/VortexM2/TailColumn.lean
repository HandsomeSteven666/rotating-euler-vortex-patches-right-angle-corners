import VortexM2.TailPoint

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def base (m : ℕ) (s b : ℝ) := ∫ y in (0:ℝ)..b, mass m s y
def edge (m : ℕ) (s b : ℝ) := mass m s b - 1
def column (m : ℕ) (d t s b : ℝ) := coeff m d t * base m s b - sqPart d t * edge m s b

theorem mass_cont (m : ℕ) (hs : Real.cos s < 1) : Continuous (mass m s) :=
  (weight_cont m).mul (continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt hs)))

theorem diff_cont (m : ℕ) (hs : Real.cos s < 1) : Continuous (diff m s) := by
  have hu : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt hs))
  have hv : Continuous (kernelUy s) := (continuous_const.sub
    (Real.continuous_cosh.mul continuous_const)).div
    ((Real.continuous_cosh.sub continuous_const).pow 2)
    (fun y => pow_ne_zero 2 (kernelN_ne_of_cos_lt hs y))
  exact (weight_cont m).mul (hv.sub (continuous_const.mul hu))

theorem edge_eq (m : ℕ) (hs : Real.cos s < 1) (b : ℝ) :
    edge m s b = ∫ y in (0:ℝ)..b, diff m s y := by
  have hh (y : ℝ) : HasDerivAt (mass m s) (diff m s y) y := by
    convert (dw m y).mul (kernelU_deriv_source s y (kernelN_ne_of_cos_lt hs y)) using 1
    unfold diff rate
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hh y)
    ((diff_cont m hs).intervalIntegrable _ _),edge]
  simp [mass,kernelU,weight]

theorem column_eq (m : ℕ) (hs : Real.cos s < 1) (d t b : ℝ) :
    column m d t s b = ∫ y in (0:ℝ)..b, model m d t s y := by
  have hi := ((mass_cont m hs).intervalIntegrable (μ:=volume) 0 b).const_mul (coeff m d t)
  have hj := ((diff_cont m hs).intervalIntegrable (μ:=volume) 0 b).const_mul (sqPart d t)
  rw [column,base,edge_eq m hs,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hj]
  rfl

theorem column_error (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Icc 0 (5*d))
    (hs : Regular d s) (hx : 64*d ≤ s) (hb : b ∈ Icc 0 (5*s)) :
    |Sector.inner m d s b t - d^2*column m d t s b| ≤ 450000*d^3*(s^2)⁻¹ := by
  obtain ⟨a,c,e⟩ := regular_cos_angles (Ioc_subset_Icc_self hd) hs.1 hs.2.1 hs.2.2
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt a y)
      (kernelN_ne_of_cos_lt c (t-y)) (kernelN_ne_of_cos_lt e (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
  have hv : Continuous (model m d t s) :=
    (continuous_const.mul (mass_cont m a)).sub (continuous_const.mul (diff_cont m a))
  rw [Sector.inner,column_eq m a,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (((weight_cont m).mul hK).intervalIntegrable _ _)
      ((continuous_const.mul hv).intervalIntegrable _ _)]
  have h0 := hd.1
  have h1 := hs.1.1
  have he := integrated (s:=5*s) (κ:=1) hb.1 (by linarith only [hb.2]) (by positivity)
    (fun y => weight m y*K m d t s y - d^2*model m d t s y)
    (show 0 ≤ 450000*d^3*(s^2)⁻¹ by positivity)
    (fun _ hy => point hm hd ht hs hx ⟨hy.1.le,hy.2.trans hb.2⟩)
  rwa [one_mul,Real.norm_eq_abs] at he

end
end VortexM2.Tail
