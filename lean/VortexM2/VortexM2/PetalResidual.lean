import VortexM2.PetalExact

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

set_option exponentiation.threshold 2048

def error (m i : ℕ) (t : ℝ) := shift m i t-(angle m t:ℂ)*multiple m i t

theorem multiple_bound (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) : ‖multiple m i t‖ ≤ 16 := by
  have hv := verified hm hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh := max_norm (prod_ok m hi) (by positivity) (Frond.position_mem ht)
  rw [Frond.time_eq] at hh
  have hn : (((prod m i).re.cost+(prod m i).im.cost:ℤ):ℝ) ≤ 16*2^246 := by
    exact_mod_cast hv.1.2
  linarith only [hh,hn]

theorem scaled (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖(m:ℂ)*shift m i t-(frequency i t:ℂ)*multiple m i t‖ ≤ 1/2^97 := by
  have hv := verified hm hi
  simp only [check,Bool.and_eq_true] at hv
  have hh := packed (diff_ok m hi) (by positivity) hv.2 (Frond.position_mem ht)
  rw [Frond.time_eq] at hh
  push_cast at hh
  linarith only [hh]

theorem residual (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) : ‖error m i t‖ ≤ 1/2^97 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := hm.1; omega)
  have he : (m:ℂ)*error m i t =
      ((m:ℂ)*shift m i t-(frequency i t:ℂ)*multiple m i t) +
      ((frequency i t-Grove.angle t:ℝ):ℂ)*multiple m i t := by
    rw [error,angle]
    push_cast
    field_simp
    ring
  have hh := norm_add_le ((m:ℂ)*shift m i t-(frequency i t:ℂ)*multiple m i t)
    (((frequency i t-Grove.angle t:ℝ):ℂ)*multiple m i t)
  rw [← he,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at hh
  have hb := mul_le_mul (Stem.frequency_bound hi ht) (multiple_bound hm hi ht)
    (norm_nonneg _) (by norm_num)
  linarith only [hh,hb,scaled hm hi ht,mul_le_mul_of_nonneg_right hp (norm_nonneg (error m i t))]

theorem joint (hm : m ∈ Icc 2 3) (hi : i+1 < 10) :
    vector m (i+1) (knot (i+1)) = vector m i (knot (i+1)) := by
  have hv := verified hm hi
  simp only [check,join,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.succ_ne_zero,
    false_or,Nat.add_sub_cancel] at hv
  rw [vector,vector,left,left,right,right,hv.1.1.1,hv.1.1.2]

end
end VortexM2.Petal
