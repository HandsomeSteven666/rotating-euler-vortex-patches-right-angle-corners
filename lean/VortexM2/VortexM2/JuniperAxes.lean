import VortexM2.JuniperTests

open Filter Set
namespace VortexM2.Juniper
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

open Calyx (value arg)
def loc (t : ℝ) := (t-128)/64

def slope (m : ℕ) (t : ℝ) := value (gradient m) 120 (loc t)
def high (m : ℕ) (t : ℝ) := value (height m) 120 (loc t)
def vector (m : ℕ) (t : ℝ) := Aspen.linear (high m t)

theorem left_arg (t : ℝ) : loc t = arg (-half) half (position 9 t) := by
  norm_num [loc,arg,half,position,Sap.span,knot]
  ring

theorem right_arg (ht : Aspen.tail t) :
    loc t ∈ Icc (-1:ℝ) 1 ∧
    arg center radiusY (Aspen.coord t) ∈ Icc (-1:ℝ) 1 ∧
    |loc t-arg center radiusY (Aspen.coord t)| ≤ 1/2^100 := by
  have h₁ := Calyx.log2.1
  have h₂ := Calyx.log2.2
  norm_num [Calyx.l2] at h₁ h₂
  unfold Aspen.tail at ht
  norm_num [loc,arg,center,radiusY,Calyx.l2,Aspen.coord]
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ht.1,ht.2,h₁,h₂]

theorem right_close {P₀ : Poly} (ht : Aspen.tail t)
    (hc : check center radiusY A P₀ 200 1 = true) (hm : Density.mass A ≤ 32*2^120) :
    |value A 120 (loc t)-Aspen.value P₀ (Aspen.coord t)| ≤ 1/2^76 := by
  have hh := sound hc (Aspen.coord_mem ht)
  rw [Int.cast_one,one_mul] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl hh).trans ?_)
  obtain ⟨hx,hy,he⟩ := right_arg ht
  have hl : 0+A.length ≤ 77 := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simpa only [Nat.zero_add] using hc.1.1.1
  have hv : (Density.mass A:ℝ) ≤ 32*2^120 := by exact_mod_cast hm
  have hg := (Calyx.terms_lip hx hy hl).trans
    (mul_le_mul hv (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8192))
      (by positivity) (by positivity))
  rw [value,value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^120)]
  linarith only [hg]

end
end VortexM2.Juniper
