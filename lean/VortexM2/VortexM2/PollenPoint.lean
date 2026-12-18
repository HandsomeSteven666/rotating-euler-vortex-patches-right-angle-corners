import VortexM2.PollenProfile

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sepal (exponent expo)
open Grove (point motion)

def estimate (m i : ℕ) (t : ℝ) := conj (Petal.vector m i t)/24

theorem switch (L : ℝ) : Limit.angle L = Grove.angle (L-1) := by
  rw [Limit.angle,Grove.angle,neg_sub]

theorem real_point (m : ℕ) (F : ℝ → ℝ) (L : ℝ) :
    point m F L = conj (expo (angle m (L-1)) (F (Limit.angle L)/Limit.angle L)) := by
  have hs : 0 < Limit.angle L := by unfold Limit.angle; positivity
  have he : angle m (L-1)*(F (Limit.angle L)/Limit.angle L) = F (Limit.angle L)/m := by
    rw [angle,← switch,div_mul_div_comm,mul_comm (m:ℝ),mul_div_mul_left _ _ hs.ne']
  rw [Sepal.expo_eq,he,point,mfoldPolarPoint,angle,← switch,polarUnit_neg]
  rw [map_mul,Complex.conj_ofReal,Complex.conjLIE_apply,starRingEnd_self_apply]

theorem exp_bound (hx : x ∈ Ioc (0:ℝ) 2) (hy : y ∈ Icc (0:ℝ) 2) (hp : |y-p| ≤ 1/2^79) :
    ‖expo x p-expo x y‖ ≤ x/2^78 := by
  have hd : ‖exponent x p-exponent x y‖ ≤ x/2^79 := by
    rw [exponent,exponent,← mul_sub,add_sub_add_right_eq_sub,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hp hx.1.le).trans_eq (by ring)
  have he := Tangent.one_term hd (by linarith only [hx.2])
  rw [show expo x p-expo x y = expo x y*(Complex.exp (exponent x p-exponent x y)-1) by
      rw [mul_sub,mul_one,expo,expo,← Complex.exp_add,add_sub_cancel],norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Sepal.expo_size hx.1.le hy.1)).trans
    (he.trans_eq (by ring))

theorem accurate (hp : Profile m F) (hi : i < 10)
    (ht : L-1 ∈ Icc (knot i) (knot (i+1))) :
    ‖point m F L-conj (Petal.model m i (L-1))‖ ≤ angle m (L-1)/2^77 := by
  have hx := Bud.extent hp.order hi ht
  have he := exp_bound hx (Bud.range hp.order hi ht) (hp.close i hi _ ht)
  have hh := Petal.complete hp.order hi ht
  rw [real_point,← map_sub,Complex.norm_conj,switch]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hh).trans (by linarith only [hx.1]))

theorem width_eq (m : ℕ) (L : ℝ) : width m (96*Limit.angle L) = 24*angle m (L-1) := by
  rw [width,switch,angle]
  ring

theorem rebuild (hm : m ∈ Icc 2 3) (F : ℝ → ℝ) (L : ℝ) :
    point m F L = 1+(width m (96*Limit.angle L):ℂ)*(-motion m F L) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hm.1;omega)
  have hn : (↑(width m (96*Limit.angle L)):ℂ) ≠ 0 := by
    have hh : 0 < width m (96*Limit.angle L) := by unfold width Limit.angle;positivity
    exact_mod_cast hh.ne'
  rw [motion,unitStep,mul_neg,mul_div_cancel₀ _ hn]
  ring

theorem moving (hp : Profile m F) (hi : i < 10)
    (ht : L-1 ∈ Icc (knot i) (knot (i+1))) :
    ‖-motion m F L-estimate m i (L-1)‖ ≤ 1/2^80 := by
  have hx := (Bud.extent hp.order hi ht).1
  have he := accurate hp hi ht
  have hq : point m F L-conj (Petal.model m i (L-1)) =
      (↑(24*angle m (L-1):ℝ):ℂ)*(-motion m F L-estimate m i (L-1)) := by
    rw [rebuild hp.order,width_eq,Petal.model,estimate,map_add,map_mul,map_one,Complex.conj_ofReal]
    push_cast
    ring
  rw [hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < 24*angle m (L-1))] at he
  apply le_of_mul_le_mul_left _ hx
  linarith only [he,hx]

end
end VortexM2.Pollen
