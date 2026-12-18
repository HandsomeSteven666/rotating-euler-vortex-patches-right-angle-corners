import VortexM2.AsterSites

open Filter Set
namespace VortexM2.Aster
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Acacia (Pair norm_delta weight delta joint mix mix_bound)
open Density (mass)
open Willow (Close)
open Myrica (site)
def light (m : ℕ) :=
  decide (100*weight (here m) ≤ 45*2^102) &&
  decide (100*weight (half m) ≤ 38*2^102) &&
  decide (100*weight (top m) ≤ 85*2^102) &&
  decide (100*joint 2 (half m) (here m) ≤ 55*2^102) &&
  decide (100*joint (-2) (half m) (here m) ≤ 55*2^102)

theorem light_all (hm : m ∈ Icc 2 3) : light m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel


def high (m : ℕ) (y : ℝ) := (top m).val y
def low (m : ℕ) (y : ℝ) := (half m).val y
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p ((here m).val y)

theorem shifted_bound (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖low m y+2*turn m p y-2*Fir.target p‖ ≤ 55/100 := by
  have hc := light_all hm
  simp only [light,joint,Bool.and_eq_true,decide_eq_true_eq] at hc
  let l : ℤ := if p then -2 else 2
  have h : 100*((mass (mix (-2) (half m).r (here m).r):ℝ)+mass (mix l (half m).i (here m).i)) ≤
      55*2^102 := by
    cases p
    · exact_mod_cast hc.1.2
    exact_mod_cast hc.2
  have hb := (add_le_add (mix_bound (-2) (half m).r (here m).r hy)
    (mix_bound l (half m).i (here m).i hy)).trans (by linarith only [h] : _ ≤ (55:ℝ)/100)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  cases p <;> norm_num [turn,low,l,Maple.pick,Complex.sub_re,Complex.sub_im,Fir.target,
    Fir.origin,Aspen.linear,Pair.val,Complex.div_ofNat_re,Complex.div_ofNat_im] at hb ⊢ <;>
    ring_nf at hb ⊢ <;> exact hb


theorem low_bound (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖low m y-Aspen.linear 1‖ ≤ 38/100 := by
  have he := light_all hm
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at he
  have hh : 100*(weight (half m):ℝ) ≤ 38*2^102 := by exact_mod_cast he.1.1.1.2
  exact (norm_delta _ hy).trans (by linarith only [hh])

theorem size (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(here m).val y‖ ≤ 39/20 ∧ ‖low m y‖ ≤ 19/10 ∧ ‖high m y‖ ≤ 12/5 := by
  have he := light_all hm
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at he
  have hh : 100*(weight (here m):ℝ) ≤ 45*2^102 := by exact_mod_cast he.1.1.1.1
  have hu : 100*(weight (top m):ℝ) ≤ 85*2^102 := by exact_mod_cast he.1.1.2
  have h : ‖Aspen.linear 1‖ ≤ 3/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Aspen.linear]
  refine ⟨?_,?_,?_⟩
  · linarith only [Willow.norm_le_norm_sub_add ((here m).val y) (Aspen.linear 1),norm_delta (here m) hy,hh,h]
  · linarith only [Willow.norm_le_norm_sub_add (low m y) (Aspen.linear 1),low_bound hm hy,h]
  unfold high
  linarith only [Willow.norm_le_norm_sub_add ((top m).val y) (Aspen.linear 1),norm_delta (top m) hy,hu,h]

end
end VortexM2.Aster
