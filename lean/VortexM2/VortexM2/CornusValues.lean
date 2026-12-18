import VortexM2.CornusFactor

open Filter Set
namespace VortexM2.Cornus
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
open Laurel (band)
def Bounds (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Aster.data m p
  let z := Ligustrum.data m 3 p
  let l := Flax.coord (band 3) (Real.log (1/2))
  let w := Ligustrum.data m 4 p
  let r := Flax.coord (band 4) (Real.log (1/2))
  let k := Ligustrum.data m 6 p
  let u := (1:ℝ)
  Close (z.d.val l y) (v.left.d.val y) 5 (1/2^83) ∧
  Close (z.h.val l y) (v.left.h.val y) 7 (1/2^83) ∧
  Close (w.d.val r y) (v.right.d.val y) 5 (1/2^83) ∧
  Close (w.h.val r y) (v.right.h.val y) 7 (1/2^83) ∧
  Close (k.d.val u y) (v.top.d.val y) 5 (1/2^83) ∧
  Close (k.h.val u y) (v.top.h.val y) 7 (1/2^83)

theorem values (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bounds m p y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Aster.sliced hm p hy
  have ha := Sage.left.real
  have hb := Spruce.right.real
  have hc := show 1 ∈ Icc (-1:ℝ) 1 by norm_num
  exact ⟨Willow.close (Ligustrum.val_d hm (by decide : 3 < 7) p ha hy) h₁ (by norm_num),
    Willow.close (Ligustrum.val_h hm (by decide : 3 < 7) p ha hy) h₂ (by norm_num),
    Willow.close (Ligustrum.val_d hm (by decide : 4 < 7) p hb hy) h₃ (by norm_num),
    Willow.close (Ligustrum.val_h hm (by decide : 4 < 7) p hb hy) h₄ (by norm_num),
    Willow.close (Ligustrum.val_d hm (by decide : 6 < 7) p hc hy) h₅ (by norm_num),
    Willow.close (Ligustrum.val_h hm (by decide : 6 < 7) p hc hy) h₆ (by norm_num)⟩

open Myrica (site)
theorem rotate (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) {p : Bool} (hx : edge p = x) :
    ‖Clover.direction m 0 (site y*x)^2-factor m p y‖ ≤ 1/2^66 := by
  rw [← hx]
  exact recover (by rw [norm_pow,Ash.direction_norm,one_pow]) (solution hp hy p)
    (near hp hy p).1 (near hp hy p).2 (residual hp.order p hy)

theorem flux (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) {p : Bool} (hx : edge p = x)
    (hc : Willow.Close Z W a b) (he : b+1/2^66*a ≤ e) :
    ‖Ash.flux m 0 (site y) x Z-factor m p y*W‖ ≤ e := by
  let q := Clover.direction m 0 (site y*x)^2
  have hq : ‖q‖ = 1 := by unfold q;rw [norm_pow,Ash.direction_norm,one_pow]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q*W) _).trans ?_
  change ‖q*Z-q*W‖+‖q*W-factor m p y*W‖ ≤ e
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,hq,one_mul]
  exact (add_le_add hc.gap (mul_le_mul (rotate hp hy hx) hc.approx (norm_nonneg _)
    (by norm_num))).trans he

end
end VortexM2.Cornus
