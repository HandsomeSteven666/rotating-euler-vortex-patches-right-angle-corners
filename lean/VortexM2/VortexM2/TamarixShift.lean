import VortexM2.TamarixOuter

open Filter Set
namespace VortexM2.Tamarix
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
open Laurel (State state)
variable {w q : State} {α β γ δ ε η μ : ℝ} {O O₀ E S V₀ T₀ X₀ Y₀ D H J K N P : ℂ}

open Sorbus (site)
theorem outer_eq (y : ℝ) : site y = Grove.angle (outer y) := Sorbus.site_eq y

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (site y)-base m y‖ ≤ 1/2^75 := by
  have ht := aligned hp.order
  simp only [validAt,Bool.and_eq_true] at ht
  have hr := checked ht.1.1 hy
  have hi := checked ht.1.2 hy
  have hb : ‖(data m).v.eval (loc (outer y))-base m y‖ ≤ 1/2^83 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add hr hi).trans (by norm_num)
  rw [outer_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (fit hp (outer_mem hy)).motion hb).trans (by norm_num))

theorem shift_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (site y) p) (turn m p y) 3 (1/2^75) := by
  refine Willow.close (α:=2) ?_ ?_ (by norm_num)
  · rw [shift,norm_neg,Maple.pick_norm]
    rw [outer_eq]
    exact (control hp (outer_mem hy)).v.exact
  rw [shift,turn,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]
  exact direction hp hy

theorem angle_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (↑(site y/m:ℝ)) (theta m y) (1/1000) (1/2^76) := by
  have ht := aligned hp.order
  simp only [validAt,Bool.and_eq_true] at ht
  have hv := checked ht.2 hy
  have he := (fit hp (outer_mem hy)).angle
  have hn := (Sorbus.window hy).ratio hp.order.1
  refine Willow.close (α:=1/5000) ?_ ?_ (by norm_num)
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn.1]
    exact hn.2
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,outer_eq]
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans (by norm_num))

end
end VortexM2.Tamarix
