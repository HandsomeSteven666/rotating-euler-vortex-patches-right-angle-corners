import VortexM2.YewStart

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

theorem rotate (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96) :
    Willow.Close (Clover.direction m 0 (Willow.phase y*x)^2) 1 1 (1/2^97) := by
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : 0 < (m:ℝ) := by linarith only [hh]
  have hd := Willow.small hy
  have hu : polarUnit 0 = 1 := by apply Complex.ext <;> simp [polarUnit]
  have h₁ : ‖Clover.direction m 0 (Willow.phase y*x)-1‖ ≤ 1/2^98 := by
    rw [Maple.zero_direction,← hu]
    refine (Stem.polar_lip _ _).trans ?_
    rw [sub_zero,abs_of_pos (div_pos (mul_pos hd.1 hx.1) hn),div_le_iff₀ hn]
    linarith only [hh,mul_le_mul hd.2 hx.2 hx.1.le (by norm_num)]
  have h₂ : Willow.Close (Clover.direction m 0 (Willow.phase y*x)) 1 1 (1/2^98) :=
    ⟨(Ash.direction_norm _ _ _).le,(norm_one (α:=ℂ)).le,h₁⟩
  have h₃ := h₂.mul h₂
  rw [sq]
  norm_num at h₃ ⊢
  exact h₃

theorem flux (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96)
    (hc : Willow.Close Z W a b) (he : 1/2^97*a+1*b ≤ e) :
    ‖Ash.flux m 0 (Willow.phase y) x Z-W‖ ≤ e := by
  have hh := ((rotate hm hy hx).mul hc).gap
  rw [one_mul] at hh
  exact hh.trans he

end
end VortexM2.Yew
