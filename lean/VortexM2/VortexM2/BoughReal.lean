import VortexM2.BoughField
import VortexM2.TangentRay
import VortexM2.BoundaryLogMotion

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (exp log)
open BoundaryLog Bridge Wall
open Canopy (coord_real factor_real axis)
open Tangent (ray)

theorem q_real (A : Wall.Poly) (z : ℝ) :
    q A z = (mellinQ (centerPolynomial (Density.decode A)) z : ℂ) := by
  rw [q,poly_real,mellinQ]
  push_cast
  rfl

theorem lift_real (hg : Frame (Hol.source A) F M) (hx : 0 < x)
    (hh : x*Limit.angle L ∈ Ioc 0 Real.pi) :
    lift A x L = ((F (x*Limit.angle L)/Limit.angle L:ℝ):ℂ) := by
  have hp : 0 < Limit.angle L := by unfold Limit.angle;positivity
  rw [lift,response,coord_real hx hh,q_real,factor_real,hg.graph _ hh,Hol.source,centerA]
  have he : (Limit.angle L:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp [he]
  ring


theorem scale_real (m : ℕ) (L : ℝ) : scale m L = ((Limit.angle L/m:ℝ):ℂ) := by
  simp only [scale,Limit.angle,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_one]

theorem ray_eq (m k : ℕ) (s t : ℝ) :
    Lens.root m k*exp (ray m s t) = Primitive.center m k s t := by
  rw [Lens.root,← turn_real,turn,turn,ray,← Complex.exp_add]
  congr 1
  ring

theorem scaled_ray (hd : 0 < d) (m : ℕ) (p t : ℝ) :
    ((d/m:ℝ):ℂ)*(axis p-((t/d:ℝ):ℂ)) = ray m (p*d) t := by
  have he : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold axis ray
  push_cast
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp [he]
  ring

theorem chord_log (ha : 0 < a) (hu : Tiny (a:ℂ)) (hx : Apart X Y) :
    log (exp (a*X)-exp (a*Y)) = (Real.log a : ℂ) + log (chord a X Y) := by
  have he : (a:ℂ)*chord a X Y = exp (a*X)-exp (a*Y) := by
    rw [chord,mul_div_cancel₀ _ hu.1]
  rw [← he,Complex.log_ofReal_mul ha (Complex.slitPlane_ne_zero (hx.log hu).1)]

theorem chunk_real (ha : 0 < a) (hu : Tiny (a:ℂ)) (hl : Apart X Y) (hr : Apart X B)
    (hx : exp (a*X) = (r:ℂ)) (hy : W*exp (a*Y) = u*V) (hb : W*exp (a*B) = V) :
    chunk a W X Y B = piece u V r / (a:ℂ) := by
  have he : jump a W X Y B = delta u V r := by
    rw [jump,delta,← hy,← hb,← hx]
    by_cases h : W = 1
    · subst W
      simp only [gap,if_pos,one_mul,chord_log ha hu hl,chord_log ha hu hr,
        add_sub_add_left_eq_sub]
    simp only [gap,if_neg h]
  rw [chunk,he,hx,hy,hb,piece,sub_mul 1 u V,one_mul]

end
end VortexM2.Bough
