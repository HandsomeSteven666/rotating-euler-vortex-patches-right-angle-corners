import VortexM2.FarQuadDelta

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem ratio (hu : 0 < u) (hv : v^2 = 1) (p y : ℝ) :
    1+delta p y (u:ℂ)⁻¹ (2*v) =
      (↑(((u+v)^2+(u*y-p)^2)/(u^2+(u*y)^2)) : ℂ) := by
  have he : (v:ℂ)^2 = 1 := by exact_mod_cast hv
  have hd : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+y^2 ≠ 0)
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hh : (u:ℂ)^2+((u:ℂ)*y)^2 = (u:ℂ)^2*(1+(y:ℂ)^2) := by ring
  push_cast
  rw [hh,delta,alpha,beta]
  field_simp
  linear_combination -((u:ℂ)^2*(1+(y:ℂ)^2)^2) * he

theorem log_factor (hu : 0 < u) (hv : v^2 = 1) (h : 0 < u+v) (p y : ℝ) :
    Complex.log (1+delta p y (u:ℂ)⁻¹ (2*v)) =
      ((Real.log ((u+v)^2+(u*y-p)^2) - Real.log (u^2+(u*y)^2) : ℝ):ℂ) := by
  have hh : 0 < (u+v)^2+(u*y-p)^2 := by positivity
  have hn : 0 < u^2+(u*y)^2 := by positivity
  rw [ratio hu hv,← Complex.ofReal_log (by positivity),Real.log_div hh.ne' hn.ne']

theorem radial (hu : 0 < u) (p y : ℝ) :
    (4:ℂ)*p*y*(u:ℂ)⁻¹/(1+(y:ℂ)^2) = Complex.ofReal (4*p*(u*y)/(u^2+(u*y)^2)) := by
  have hd : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+y^2 ≠ 0)
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  push_cast
  rw [show (u:ℂ)^2+((u:ℂ)*y)^2 = (u:ℂ)^2*(1+(y:ℂ)^2) by ring]
  field_simp
  ring

end
end VortexM2.FarQuad
