import VortexM2.RotatingCovariance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory
namespace VortexM2
set_option maxHeartbeats 600000

noncomputable def pullbackTest (Ω : ℝ) (φ : ℝ × ℂ → ℝ) (t : ℝ) (y : ℂ) : ℝ :=
  φ (t, polarUnit (Ω*t)*y)

theorem polarUnit_hasDerivAt (θ : ℝ) :
    HasDerivAt polarUnit (Complex.I * polarUnit θ) θ := by
  have hcos0 : HasFDerivAt (fun r : ℝ => (r:ℂ)) Complex.ofRealCLM (Real.cos θ) :=
    Complex.ofRealCLM.hasFDerivAt
  have hsin0 : HasFDerivAt (fun r : ℝ => (r:ℂ)) Complex.ofRealCLM (Real.sin θ) :=
    Complex.ofRealCLM.hasFDerivAt
  have hcos := hcos0.comp_hasDerivAt (𝕜 := ℝ) (f := Real.cos) θ (Real.hasDerivAt_cos θ)
  have hsin := hsin0.comp_hasDerivAt (𝕜 := ℝ) (f := Real.sin) θ (Real.hasDerivAt_sin θ)
  have H := hcos.add (hsin.mul_const Complex.I)
  convert H using 1
  · funext x
    apply Complex.ext <;> simp only [polarUnit,Function.comp_apply,Complex.ofRealCLM_apply,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
      zero_add,add_zero,sub_zero,zero_sub]
  · apply Complex.ext <;> simp only [polarUnit,Function.comp_apply,Complex.ofRealCLM_apply,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
      zero_add,add_zero,sub_zero,zero_sub]

theorem rotatingPosition_timeDerivative (Ω : ℝ) (t : ℝ) (y : ℂ) :
    HasDerivAt (fun s : ℝ => polarUnit (Ω*s)*y)
      (polarUnit (Ω*t)*((Ω:ℂ)*Complex.I*y)) t := by
  have h := ((polarUnit_hasDerivAt (Ω*t)).scomp t ((hasDerivAt_id t).const_mul Ω)).mul_const y
  convert h using 1
  simp only [Complex.real_smul]
  ring

theorem pullbackTest_timeDerivative {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (Ω t : ℝ) (y : ℂ) :
    HasDerivAt (fun s => pullbackTest Ω φ s y)
      (fderiv ℝ φ (t,polarUnit (Ω*t)*y)
        (1, polarUnit (Ω*t)*((Ω:ℂ)*Complex.I*y))) t := by
  let x := (t,polarUnit (Ω*t)*y)
  have hF : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hφ.differentiable (by simp)) x).hasFDerivAt
  let k : ℝ → ℝ × ℂ := fun s => (s,polarUnit (Ω*s)*y)
  have hk : HasDerivAt k ((1:ℝ),polarUnit (Ω*t)*((Ω:ℂ)*Complex.I*y)) t :=
    (hasDerivAt_id t).prodMk (rotatingPosition_timeDerivative Ω t y)
  exact hF.comp_hasDerivAt (𝕜 := ℝ) (f := k) t hk

theorem pullbackTest_spaceDerivative {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (Ω t : ℝ) (y w : ℂ) :
    fderiv ℝ (pullbackTest Ω φ t) y w =
      fderiv ℝ φ (t,polarUnit (Ω*t)*y) (0,polarUnit (Ω*t)*w) := by
  let a := polarUnit (Ω*t)
  let e := unitComplexRotation a (polarUnit_norm _)
  let x := (t,a*y)
  have ht : HasFDerivAt (fun _ : ℂ => t) (0 : ℂ →L[ℝ] ℝ) y := hasFDerivAt_const t y
  have he : HasFDerivAt (fun v : ℂ => e v) e.toContinuousLinearMap y :=
    e.toContinuousLinearMap.hasFDerivAt
  have h := ht.prodMk he
  have hF : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hφ.differentiable (by simp)) x).hasFDerivAt
  have hc := hF.comp y h
  exact DFunLike.congr_fun hc.fderiv w

theorem pullbackTest_material_split {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (Ω t : ℝ) (y V : ℂ) :
    fderiv ℝ φ (t,polarUnit (Ω*t)*y) (1,polarUnit (Ω*t)*V) =
      deriv (fun s => pullbackTest Ω φ s y) t +
      fderiv ℝ (pullbackTest Ω φ t) y (V-(Ω:ℂ)*Complex.I*y) := by
  rw [(pullbackTest_timeDerivative hφ Ω t y).deriv, pullbackTest_spaceDerivative hφ Ω t]
  rw [← map_add]
  congr 1
  apply Prod.ext
  · simp
  · change polarUnit (Ω*t)*V =
      polarUnit (Ω*t)*((Ω:ℂ)*Complex.I*y) + polarUnit (Ω*t)*(V-(Ω:ℂ)*Complex.I*y)
    ring

#print axioms pullbackTest_material_split
end VortexM2
