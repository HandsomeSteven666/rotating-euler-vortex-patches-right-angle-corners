import VortexM2.PetalResidual

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sepal (exponent expo)

def factor (m i : ℕ) (t : ℝ) := Complex.exp (-exponent (angle m t) (approx m i t))
def model (m i : ℕ) (t : ℝ) := 1+(angle m t:ℂ)*vector m i t
def adjusted (m i : ℕ) (t : ℝ) := factor m i t*model m i t-1

theorem angle_deriv (m : ℕ) (t : ℝ) : HasDerivAt (angle m) (-angle m t) t := by
  rw [angle,← neg_div]
  exact (Stem.angle_deriv t).div_const _

theorem backward (m i : ℕ) (t : ℝ) : HasDerivAt (factor m i)
    (factor m i t*(-(angle m t:ℂ)*velocity m i t)) t := by
  have he := (((angle_deriv m t).ofReal_comp.neg.mul
    ((Stem.derive (Bud.word m i) i t).ofReal_comp.add_const Complex.I)).neg).cexp
  convert he using 1
  rw [factor,velocity,exponent,approx]
  push_cast
  ring

theorem adjust_deriv (m i : ℕ) (t : ℝ) :
    HasDerivAt (adjusted m i) (factor m i t*(angle m t:ℂ)*error m i t) t := by
  have he := ((backward m i t).mul
    (((angle_deriv m t).ofReal_comp.mul (vector_deriv m i t)).const_add 1)).sub_const 1
  convert he using 1
  rw [error,shift,multiple]
  push_cast
  ring

theorem adjust_eq (m i : ℕ) (t : ℝ) :
    adjusted m i t = factor m i t*(model m i t-expo (angle m t) (approx m i t)) := by
  rw [adjusted,mul_sub,factor,expo,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

theorem factor_size (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) : ‖factor m i t‖ ≤ 128 := by
  have hx := Bud.extent hm hi ht
  have hy := Bud.range hm hi ht
  have he : (-exponent (angle m t) (approx m i t)).re ≤ 4 := by
    simp only [exponent,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.I_re,neg_zero,zero_mul,sub_zero,add_zero,neg_mul,neg_neg]
    exact (mul_le_mul hx.2 hy.2 hy.1 (by norm_num)).trans (by norm_num)
  rw [factor,Complex.norm_exp]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (4:ℝ) = 4*(1:ℝ) by norm_num,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 4).trans (by norm_num)

theorem monotone_angle (m : ℕ) (hh : t ≤ s) : angle m s ≤ angle m t := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hh)) Real.pi_pos.le) (by positivity)

end
end VortexM2.Petal
