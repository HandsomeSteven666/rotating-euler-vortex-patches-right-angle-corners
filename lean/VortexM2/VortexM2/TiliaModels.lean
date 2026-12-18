import VortexM2.TiliaSites
import VortexM2.TiliaHeight

open Filter Set
namespace VortexM2.Tilia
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
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p ((here m).val y)
def low (m : ℕ) (y : ℝ) := (half m).val y

theorem later (hy : y ∈ Icc (-1:ℝ) 1) : Catalpa.narrow (Cassis.phase y) := Catalpa.window hy

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (Cassis.phase y) p) (turn m p y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (mid_fit hy) hy hc.1.1
  rw [mid_eq] at hh
  rw [shift,turn]
  apply Willow.Close.neg
  apply Willow.close (α:=3/2)
  · rw [Maple.pick_norm]
    exact Catalpa.direction hp (later hy)
  · rw [Maple.pick_sub,Maple.pick_norm]
    exact hh
  norm_num

theorem constant (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (Cassis.turn m p y) (turn m p y) 3 (1/2^73) := by
  have ht := direction hp hy p
  have hh := (Cassis.shift_ok hp hy p).gap
  rw [norm_sub_rev] at hh
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add hh ht.exact)) ?_
    (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh ht.gap).trans (by norm_num))

theorem small (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (Cassis.phase y*(1/2))) (low m y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (half_fit hy) hy hc.1.2
  rw [half_eq] at hh
  have hl := later hy
  have ha : Catalpa.narrow (Cassis.phase y*(1/2)) :=
    ⟨mul_pos hl.1 (by norm_num),by linarith only [hl.1,hl.2]⟩
  exact Willow.close (Catalpa.direction hp ha) hh (by norm_num)

theorem large (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (Cassis.phase y*96)) (high m y) 2 (1/2^74) := by
  have hc := passed hp.order
  simp only [test,Bool.and_eq_true] at hc
  have hh := vector hp (top_fit hy) hy hc.2
  rw [top_eq] at hh
  refine ⟨(Willow.norm_le_norm_sub_add _ (high m y)).trans ?_,(size hp.order hy).2.trans (by norm_num),hh⟩
  exact (add_le_add hh (size hp.order hy).2).trans (by norm_num)

end
end VortexM2.Tilia
