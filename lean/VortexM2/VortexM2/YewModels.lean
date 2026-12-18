import VortexM2.YewSites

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

open Willow (Close)
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p (vec (here m) y)
def low (m : ℕ) (y : ℝ) := vec (half m) y
def high (m : ℕ) (y : ℝ) := vec (top m) y

theorem later (hy : y ∈ Icc (-1:ℝ) 1) : late (Willow.phase y) := by
  have h := Willow.small hy
  exact ⟨h.1,h.2.trans (by norm_num)⟩

theorem far (hy : y ∈ Icc (-1:ℝ) 1) : late (Willow.phase y*96) := by
  have h := Willow.small hy
  exact ⟨mul_pos h.1 (by norm_num),by linarith only [h.2]⟩

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (Willow.phase y) p) (turn m p y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (mid_fit hy) hy hc.1.1
  rw [mid_eq] at hh
  rw [shift,turn]
  apply Willow.Close.neg
  apply Willow.close (α:=3/2)
  · rw [Maple.pick_norm]
    exact Reed.direction hp (later hy)
  · rw [Maple.pick_sub,Maple.pick_norm]
    exact hh
  norm_num

theorem constant (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (Willow.shiftAt m p y) (turn m p y) 3 (1/2^73) := by
  have ht := direction hp hy p
  have hh := Willow.shift_close hp hy p
  rw [norm_sub_rev] at hh
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add hh ht.exact)) ?_
    (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh ht.gap).trans (by norm_num))

theorem small (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (Willow.phase y*(1/2))) (low m y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (half_fit hy) hy hc.1.2
  rw [half_eq] at hh
  have hl := later hy
  have ha : late (Willow.phase y*(1/2)) :=
    ⟨mul_pos hl.1 (by norm_num),by linarith only [hl.1,hl.2]⟩
  exact Willow.close (Reed.direction hp ha) hh (by norm_num)

theorem large (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (Willow.phase y*96)) (high m y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (top_fit hy) hy hc.2
  rw [top_eq] at hh
  exact Willow.close (Reed.direction hp (far hy)) hh (by norm_num)

end
end VortexM2.Yew
