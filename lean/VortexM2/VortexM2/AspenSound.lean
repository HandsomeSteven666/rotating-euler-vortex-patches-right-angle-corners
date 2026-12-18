import VortexM2.AspenChecks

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

variable {R₀ : ℤ} {b₀ : Block}
def value (p : Poly) (x : ℝ) := Calyx.value p 200 x

theorem encode_residual (hp : A.length ≤ 65)
    (hb : Exact width b₀ (fun x => den x^98*R₀*F x)) :
    Exact width (residual A R₀ b₀) (fun x =>
      den x^98*R₀*2^201*(value A x-F x)) := by
  apply ((((power_ok 98).times (Frond.exact_cheb width (D:=64) hp)).scale R₀).plus
    (hb.scale (-(2^201)))).congr
  intro x
  rw [value,Calyx.value]
  push_cast
  ring

set_option exponentiation.threshold 2048

theorem sound (hc : check A R₀ b₀ = true) (hr : 10^31 ≤ R₀)
    (hb : Exact width b₀ (fun x => den x^98*R₀*F x)) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value A x-F x| ≤ 1/2^88 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he := (encode_residual hc.1.1 hb).bound hc.2 hx
  have hu : (10:ℝ)^31 ≤ R₀ := by exact_mod_cast hr
  have hl := mul_le_mul (pow_le_pow_left₀ (by norm_num) (lower hx) 98) hu
    (by positivity) (pow_nonneg (positive hx).le _)
  have hh : 0 < (R₀:ℝ) := by linarith only [hu]
  have hd := positive hx
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < den x^98*R₀*2^201)] at he
  push_cast at he
  linarith only [he,mul_le_mul_of_nonneg_right hl (abs_nonneg (value A x-F x))]

theorem target_ok (hm : m ∈ Icc 2 3) :
    Exact width (target m) (fun x =>
      den x^98*(↑((10:ℤ)^31):ℝ)*mellinQ (Sepal.source m) (1/den x)) := by
  have ht := (tested hm).1
  simp only [inputs,Bool.and_eq_true,decide_eq_true_eq] at ht
  apply local_congr (((power_ok 98).scale (10^31)).plus ((transformed ht.1).scale (-1)))
  intro x hx
  rw [arg,Bud.source_eq,Bud.raw_source,mellinQ]
  push_cast
  have hh := (positive hx).ne'
  field_simp only [hh]
  ring

theorem grad_ok (hm : m ∈ Icc 2 3) :
    Exact width (grad m) (fun x =>
      den x^98*Birch.price*Birch.kernel (Sepal.source m) (1/den x)) := by
  have ht := (tested hm).1
  simp only [inputs,Bool.and_eq_true,decide_eq_true_eq] at ht
  apply local_congr (scale_ok.times (transformed ht.2))
  intro x hx
  rw [arg,(Birch.valid m).original _ (inside hx),Bud.raw_source]
  ring

theorem height_close (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value (height m) x-mellinQ (Sepal.source m) (1/den x)| ≤ 1/2^88 :=
  sound (F:=fun y => mellinQ (Sepal.source m) (1/den y))
    (tested hm).2.1 le_rfl (target_ok hm) hx

theorem gradient_close (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value (gradient m) x-Birch.kernel (Sepal.source m) (1/den x)| ≤ 1/2^88 :=
  sound (F:=fun y => Birch.kernel (Sepal.source m) (1/den y))
    (tested hm).2.2 (by decide) (grad_ok hm) hx

end
end VortexM2.Aspen
