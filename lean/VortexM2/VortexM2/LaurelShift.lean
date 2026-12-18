import VortexM2.LaurelOuter

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
theorem outer_mem (hy : y ∈ Icc (-1:ℝ) 1) : outer y ∈ Icc (32:ℝ) 128 := by
  rw [outer]
  constructor <;> linarith only [hy.1,hy.2]

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (phase y)-base m y‖ ≤ 1/2^75 := by
  have ht := passed hp.order
  simp only [check,Bool.and_eq_true] at ht
  have hr := checked ht.1.1 hy
  have hi := checked ht.1.2 hy
  have hb : ‖Holly.vector m (outer y)-base m y‖ ≤ 1/2^89 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add hr hi).trans (by norm_num)
  rw [outer_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Holly.fit hp (outer_mem hy)).motion hb).trans (by norm_num))

theorem shift_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (phase y) p) (turn m p y) 3 (1/2^75) := by
  have hl : late (phase y) := by rw [phase_eq];exact Elm.later (by decide : 8 ≤ 8) hy
  refine Willow.close (α:=3/2) ?_ ?_ (by norm_num)
  · rw [shift,norm_neg,Maple.pick_norm]
    exact Reed.direction hp hl
  rw [shift,turn,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]
  exact direction hp hy

theorem angle_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (↑(phase y/m:ℝ)) (theta m y) (1/2^40) (1/2^76) := by
  have ht := passed hp.order
  simp only [check,Bool.and_eq_true] at ht
  have hb := checked ht.2 hy
  have he := (real_bounds hp (outer_mem hy)).2
  have hh := (Holly.control hp (outer_mem hy)).e
  have hu : ‖(↑((Holly.data m).e.val (outer y)):ℂ)-theta m y‖ ≤ 1/2^78 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hb.trans (by norm_num)
  rw [outer_eq]
  exact connect he hh hu (by norm_num) (by norm_num)

end
end VortexM2.Laurel
