import VortexM2.CytisusModels

open Filter Set
namespace VortexM2.Cytisus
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

theorem taylor (hz : ‖z‖ ≤ 1/4) :
    ‖Complex.log (1+z)-Complex.logTaylor 33 z‖ ≤ 1/2^66 := by
  have ha : 1/2 ≤ 1-‖z‖ := by linarith only [hz]
  have hb := one_div_le_one_div_of_le (by norm_num) ha
  rw [one_div] at hb
  norm_num at hb
  refine (Complex.norm_log_sub_logTaylor_le 32 (z:=z) (by linarith only [hz])).trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz 33) hb (by positivity)
    (by positivity)).trans (by norm_num)

open Myrica (site)
open Willow (Close)
open Complex (log)

theorem top_log (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : Cotinus.window (site y)) (p : Bool) :
    Close (log (1+shift m F (site y) p/Aster.upper m F y))
      (Aralia.view (endp m p) y) 3 (1/2^64) := by
  have ha := taylor (Aster.ratio_bound hp hy hd p)
  have hb := finalLog hp hy hd p
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add ha hb.exact))
    ?_ (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ha hb.gap).trans (by norm_num))

theorem side_log (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (log (Aster.fixed m F y+shift m F (site y) p)-log (Aster.fixed m F y))
      (delta m p y) 13 (1/2^62) := by
  have ha := Aster.compare (Aster.shifted_near hp hy p) (Aster.base_near hp hy)
  have hb := delta_ok hp hy p
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add ha hb.exact))
    ?_ (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ha hb.gap).trans (by norm_num))

end
end VortexM2.Cytisus
