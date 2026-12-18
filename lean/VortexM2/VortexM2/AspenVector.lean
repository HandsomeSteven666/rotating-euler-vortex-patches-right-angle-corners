import VortexM2.AspenProfile

open Filter Set
namespace VortexM2.Aspen
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (angle)

def linear (y : ℝ) := -((y:ℂ)+Complex.I)

theorem linearize (hx : x ∈ Ioc (0:ℝ) (1/2^126)) (hy : y ∈ Icc (0:ℝ) 5) :
    ‖(Sepal.expo x y-1)/(x:ℂ)-linear y‖ ≤ 1/2^120 := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hb : ‖(y:ℂ)+Complex.I‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1,Complex.norm_I]
    linarith only [hy.2]
  have hc : ‖Sepal.exponent x y‖ ≤ x*6 := by
    rw [Sepal.exponent,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left hb hx.1.le
  have he := (Complex.norm_exp_sub_one_sub_id_le
    (hc.trans (by linarith only [hx.2]))).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2)
  rw [div_sub' hn,show (x:ℂ)*linear y = Sepal.exponent x y by
    rw [linear,Sepal.exponent,mul_neg,neg_mul],Sepal.expo,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx.1,div_le_iff₀ hx.1]
  linarith only [he,hx.1,mul_le_mul_of_nonneg_left hx.2 hx.1.le]

theorem vector_eq (m : ℕ) (F : ℝ → ℝ) (t : ℝ) :
    Maple.vector m F (angle t) =
      (Sepal.expo (Bud.angle m t) (F (angle t)/angle t)-1)/↑(Bud.angle m t) := by
  have he := Pollen.real_point m F (t+1)
  rw [Grove.point,Pollen.switch,add_sub_cancel_right] at he
  rw [Maple.vector,he,starRingEnd_self_apply]
  rfl

theorem vector (hp : Profile m F M) (ht : tail t) :
    ‖Maple.vector m F (angle t)-linear (value (height m) (coord t))‖ ≤ 1/2^86 := by
  have hm := hp.order
  have hs := phase_mem ht
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hx : Bud.angle m t ∈ Ioc (0:ℝ) (1/2^126) :=
    ⟨div_pos hs.1 (by linarith only [hm']),
      (Petal.monotone_angle m ht.1).trans (Petal.tiny hm)⟩
  have hc := hp.graph.frame.cap _ hs
  have hy : F (angle t)/angle t ∈ Icc (0:ℝ) 5 :=
    ⟨div_nonneg hc.1 hs.1.le,(div_le_iff₀ hs.1).mpr hc.2.2⟩
  rw [vector_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (linearize hx hy) le_rfl).trans ?_)
  rw [linear,linear,neg_sub_neg,add_sub_add_right_eq_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  linarith only [ratio hp ht]

end
end VortexM2.Aspen
