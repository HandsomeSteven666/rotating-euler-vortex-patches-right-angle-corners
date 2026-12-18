import VortexM2.OrchidAccum

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {q : Bank}

set_option exponentiation.threshold 4096

theorem majorant (hm : m ∈ Icc 2 3) : (2:ℝ)^1690 ≤ denominator m := by
  have hi : (2:ℤ)^1690 ≤ denominator m := by
    obtain ⟨_,_⟩ := hm
    interval_cases m <;> decide +kernel
  exact_mod_cast hi

theorem correction_bound (he : verify m q = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |Calyx.value (row q.err) 76 x| ≤ (Calyx.limit m:ℝ)/10^13 := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at he
  have hv : 10^13*(Density.mass (row q.err):ℝ) ≤ (Calyx.limit m:ℝ)*2^76 := by
    exact_mod_cast he.1
  rw [Calyx.value,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^76)]
  linarith only [hv,Sepal.bound (row q.err) 0 hx]

theorem bound (hm : m ∈ Icc 2 3) (he : verify m q = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |result m q x| ≤ (Calyx.limit m:ℝ)/10^13+1/2^56 := by
  have hh := correction_bound he hx
  have hp := majorant hm
  rw [verify,Bool.and_eq_true] at he
  have hg := (residual_ok hm q).bound he.2 hx
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by positivity) hp)] at hg
  have hl := mul_le_mul_of_nonneg_right hp (abs_nonneg (result m q x-Calyx.value (row q.err) 76 x))
  have h := abs_sub_le (result m q x) (Calyx.value (row q.err) 76 x) 0
  rw [sub_zero,sub_zero] at h
  push_cast at hg
  linarith only [hg,hh,hl,h]

theorem enough (hm : m ∈ Icc 2 3) (hl : 1 ≤ L) :
    (Calyx.limit m:ℝ)/10^13+1/2^56+1/2^46 ≤ Pollen.budget (rateC m) L := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> norm_num [Calyx.limit,rateC,Pollen.budget] <;> linarith only [hl]

end
end VortexM2.Orchid
