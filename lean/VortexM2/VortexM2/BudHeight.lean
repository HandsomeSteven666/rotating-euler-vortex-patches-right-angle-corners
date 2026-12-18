import VortexM2.BudEvaluate

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

set_option exponentiation.threshold 2048
set_option maxHeartbeats 800000

def proxy (m i : ℕ) (t : ℝ) :=
  Sepal.base i t*(1-Sepal.zeta i t*mapped m i (position i t))

theorem residue_ok (m i : ℕ) : Exact width (residue m i) (fun x =>
    (2:ℝ)^1089*10^31*(2*Sepal.factor*poly (word m i) x-
      (2*Sepal.factor-poly (coeff i) x)*(1-zCoord i x*mapped m i x))) := by
  apply (((point_ok _).scale _).plus (((diff_ok i).times (normalized_ok m i)).scale (-1))).congr
  intro x
  rw [Sepal.factor,base]
  push_cast
  ring

theorem numeric (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx m i t-proxy m i t| ≤ 1/2^83 := by
  have he := (residue_ok m i).bound (tested hm hi) (Frond.position_mem ht)
  have hp : |Sepal.factor-Real.pi| ≤ 1/2^120 := Stem.link_pi
  have hh : 3 ≤ Sepal.factor := by linarith only [(abs_le.mp hp).1,Real.pi_gt_d2]
  have hu : 0 < Sepal.factor := by linarith only [hh]
  have hx : 2*Sepal.factor*poly (word m i) (position i t)-
      (2*Sepal.factor-poly (coeff i) (position i t))*
      (1-zCoord i (position i t)*mapped m i (position i t)) =
      2*Sepal.factor*(approx m i t-proxy m i t) := by
    unfold approx proxy Sepal.base frequency Sepal.zeta Sepal.value zCoord evaluated
    field_simp
    ring
  rw [hx,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^1089*10^31),abs_mul,
    abs_of_pos (by positivity : 0 < 2*Sepal.factor)] at he
  push_cast at he
  have hl := mul_le_mul_of_nonneg_right hh (abs_nonneg (approx m i t-proxy m i t))
  linarith only [he,hl]

theorem base_bound (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |Sepal.base i t| ≤ 2 := by
  have hh := Mask.near (Sepal.time_domain hi ht)
  have h₁ : 0 ≤ Mask.angle t/(2*Real.pi) := div_nonneg hh.pos.le (by positivity)
  have h₂ : Mask.angle t/(2*Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [hh.le,hh.domain.2,Real.pi_pos])
  have hp := abs_le.mp (Sepal.base_close hi ht)
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,h₁,h₂]

theorem height (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx m i t-Sepal.height (Sepal.source m) i t| ≤ 1/2^80 := by
  have hz := Sepal.zeta_mem hi ht
  refine (abs_sub_le _ (proxy m i t) _).trans ((add_le_add_right (numeric hm hi ht) _).trans ?_)
  rw [proxy,Sepal.height,mellinQ,← mul_sub,sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_mul,abs_of_nonneg hz.1,abs_sub_comm]
  have he := (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (substituted m hi ht)
  have hh := mul_le_mul (base_bound hi ht) he (mul_nonneg hz.1 (abs_nonneg _)) (by norm_num)
  linarith only [hh]

end
end VortexM2.Bud
