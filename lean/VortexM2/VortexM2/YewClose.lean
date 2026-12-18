import VortexM2.YewTests

open Filter Set
namespace VortexM2.Yew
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
open Juniper (loc height check)
open Sage (row atY)
variable {w : ℕ} {a₀ : ℤ}

def Fit (t y : ℝ) (a : ℤ) :=
  t ∈ Icc (64:ℝ) 192 ∧ arg a radY y ∈ Icc (-1:ℝ) 1 ∧
  |loc t-arg a radY y| ≤ 1/2^100

theorem pull (ht : Fit t y a₀) (hu : y ∈ Icc (-1:ℝ) 1)
    (hc : check a₀ radY A (row w) 102 1 = true) (hm : Density.mass A ≤ 32*2^120) :
    |value A 120 (loc t)-atY w y| ≤ 1/2^76 := by
  have hh := Juniper.sound hc hu
  rw [Int.cast_one,one_mul] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl hh).trans ?_)
  obtain ⟨ht,hy,he⟩ := ht
  have hx : loc t ∈ Icc (-1:ℝ) 1 := by
    rw [loc]
    constructor <;> linarith only [ht.1,ht.2]
  have hl : 0+A.length ≤ 77 := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simpa only [Nat.zero_add] using hc.1.1.1
  have hv : (Density.mass A:ℝ) ≤ 32*2^120 := by exact_mod_cast hm
  have hg := (Calyx.terms_lip hx hy hl).trans
    (mul_le_mul hv (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8192))
      (by positivity) (by positivity))
  rw [value,value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^120)]
  linarith only [hg]


def vec (w : ℕ) (y : ℝ) := Aspen.linear (atY w y)

theorem vector (hp : Profile m F M) (ht : Fit t y a₀) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : check a₀ radY (height m) (row w) 102 1 = true) :
    ‖Maple.vector m F (Grove.angle t)-vec w y‖ ≤ 1/2^74 := by
  have hm := (Juniper.verified hp.order).2
  simp only [Juniper.right,Bool.and_eq_true,decide_eq_true_eq] at hm
  have hh := pull ht hy hc hm.1.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Juniper.fit hp t ht.1).2 le_rfl).trans ?_)
  rw [Juniper.vector,vec,Aspen.linear,Aspen.linear,neg_sub_neg,add_sub_add_right_eq_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,Juniper.high]
  linarith only [hh]

end
end VortexM2.Yew
