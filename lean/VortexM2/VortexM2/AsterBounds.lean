import VortexM2.AsterHeight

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

open Myrica (site)
open Willow (Close)
open Acacia (Pair)
theorem turn_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖shift m F (site y) p‖ ≤ 197/100 := by
  rw [shift,norm_neg,Maple.pick_norm]
  exact (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (mid_ok hp hy) (size hp.order hy).1).trans (by norm_num))

theorem low_norm (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (site y*(1/2))‖ ≤ 39/20 :=
  (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (half_ok hp hy) (size hp.order hy).2.1).trans (by norm_num))

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (site y) p) (turn m p y) 2 (1/2^74) := by
  refine Willow.close (turn_bound hp hy p) ?_ (by norm_num)
  rw [shift,turn,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]
  exact mid_ok hp hy

theorem constant (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (Myrica.turn m p y) (turn m p y) 3 (1/2^73) := by
  have ht := direction hp hy p
  have hh := (Myrica.shift_ok hp hy p).gap
  rw [norm_sub_rev] at hh
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add hh ht.exact)) ?_
    (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh ht.gap).trans (by norm_num))

theorem small (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (site y*(1/2))) (low m y) 2 (1/2^74) :=
  Willow.close (low_norm hp hy) (half_ok hp hy) (by norm_num)

theorem large (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (site y*Real.exp 2)) (high m y) 3 (1/2^74) := by
  refine ⟨(Willow.norm_le_norm_sub_add _ (high m y)).trans ?_,(size hp.order hy).2.2.trans (by norm_num),
    top_ok hp hy⟩
  exact (add_le_add (top_ok hp hy) (size hp.order hy).2.2).trans (by norm_num)

end
end VortexM2.Aster
