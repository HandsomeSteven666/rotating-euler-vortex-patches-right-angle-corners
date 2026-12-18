import VortexM2.CalyxTransfer

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {q : Chart} {B₀ : Bundle}

def rateC (m : ℕ) : ℝ := if m = 2 then 5/10^13 else 2/10^9
def GoalAt (m i : ℕ) (x : ℝ) := ∃ j < 10,
  place i x-1 ∈ Icc (knot j) (knot (j+1)) ∧
  |Pollen.base m i j (entry m) x| ≤ Pollen.budget (rateC m) (place i x)

theorem correct (hc : audit m B₀ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |correction B₀ y| ≤ (limit m:ℝ)/10^13 := by
  rw [audit,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hv : 10^13*(Density.mass (row B₀.err):ℝ) ≤ (limit m:ℝ)*2^76 := by exact_mod_cast hc.1
  rw [correction,value,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^76)]
  linarith only [hv,Sepal.bound (row B₀.err) 0 hy]

theorem residue_bound (hm : m ∈ Icc 2 3) (hc : audit m B₀ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |total m B₀ y-correction B₀ y| ≤ 1/2^64 := by
  rw [audit,Bool.and_eq_true] at hc
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have he := (total_ok hm _).bound hc.2 hy
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < m*2^314)] at he
  push_cast at he
  linarith only [he,mul_le_mul_of_nonneg_right hp (abs_nonneg (total m B₀ y-correction B₀ y))]

theorem sufficient (hm : m ∈ Icc 2 3) (hl : 1 ≤ L) :
    (limit m:ℝ)/10^13+1/2^64+1/2^74 ≤ Pollen.budget (rateC m) L := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> norm_num [limit,rateC,Pollen.budget] <;> linarith only [hl]

theorem goal (hm : m ∈ Icc 2 3) (h : Align q i j) (hc : test m i j q B₀ = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hj : j < 10)
    (hs : place i x-1 ∈ Icc (knot j) (knot (j+1))) (ht : In q (place i x-1)) : GoalAt m i x := by
  obtain ⟨y,hy,he⟩ := hit ht
  have ha := error hm hj h hc hx hy he hs
  simp only [test,Bool.and_eq_true] at hc
  have hb := residue_bound hm hc.2 hy
  have hd := correct hc.2 hy
  have hl : 1 ≤ place i x := by
    have ht := (Sap.knot_mono.monotone (Nat.zero_le j)).trans hs.1
    rw [knot] at ht
    linarith only [ht]
  refine ⟨j,hj,hs,le_trans ?_ (sufficient hm hl)⟩
  have insert (a b c : ℝ) : |a| ≤ |c|+|b-c|+|a-b| := by
    have h₁ := abs_sub_le a b 0
    have h₂ := abs_sub_le b c 0
    rw [sub_zero,sub_zero] at h₁ h₂
    linarith only [h₁,h₂]
  exact (insert _ _ _).trans (add_le_add (add_le_add hd hb) ha)

end
end VortexM2.Calyx
