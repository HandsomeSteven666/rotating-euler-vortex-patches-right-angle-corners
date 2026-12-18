import VortexM2.WisteriaBand

open Filter Set
namespace VortexM2.Wisteria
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

open BoundaryLog (Small ratio series piece)
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

theorem Band.move (h : Band d x) (hp : Profile m F M) (p : Bool) :
    ‖shift m F d p‖ ≤ 2 := by
  rw [shift,norm_neg,Maple.pick_norm]
  exact (vector_bounds hp h.win.1 h.outer).2

theorem Band.outer_diff (h : Band d x) (hp : Profile m F M) (p : Bool) :
    ‖1-vertex m F d p‖ ≤ 2*(d/m) := by
  rw [Cotinus.gap hp h.win p,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (h.win.ratio hp.order.1).1,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.move hp p) (h.win.ratio hp.order.1).1.le

theorem Band.small (h : Band d x) (hp : Profile m F M) (p : Bool) :
    Small (vertex m F d p) (Clover.direction m 0 (d*x)) (rad m (F (d*x))) := by
  let c := Clover.direction m 0 (d*x)
  let v := (1-vertex m F d p)*c
  let r := rad m (F (d*x))
  have he := (h.win.ratio hp.order.1).1
  have hv : ‖v‖ ≤ 2*(d/m) := by
    unfold v
    rw [norm_mul,show ‖c‖ = 1 from Ash.direction_norm _ _ _,mul_one]
    exact h.outer_diff hp p
  have hh : 8*(d/m) ≤ ‖(r:ℂ)-c‖ := by
    rw [lengths hp.order.1 h.phase F,show d*x/m = d/(m:ℝ)*x by ring,mul_assoc,mul_comm 8]
    exact mul_le_mul_of_nonneg_left (h.floor hp) he.le
  have hd : 0 < ‖(r:ℂ)-c‖ := by linarith only [hh,he]
  refine ⟨norm_pos_iff.mp hd,?_,?_⟩
  · change ‖v/((r:ℂ)-c)‖ ≤ 1/4
    rw [norm_div,div_le_iff₀ hd]
    linarith only [hh,hv]
  have h₁ : ‖v‖ < ‖(r:ℂ)-c‖ := by linarith only [hv,hh,he]
  have h₂ : ((r:ℂ)-c).re < 0 → ‖v‖ < |((r:ℂ)-c).im| := by
    intro hl
    rw [Complex.sub_re,Complex.ofReal_re] at hl
    have hr : 0 < r := Real.exp_pos _
    have ht := Sap.distance hp.order.1 (show 0 < m by have := hp.order.1;omega) h.phase
      (show 0 ≤ c.re by linarith only [hl,hr])
    change 5/8*(d*x/m) ≤ ‖(c.re:ℂ)-c‖ at ht
    rw [show d*x/m = d/(m:ℝ)*x by ring] at ht
    have hn : ‖(c.re:ℂ)-c‖ ≤ |c.im| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [BoundaryLog.norm_sq,sq_abs,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
    linarith only [hv,ht,hn,he,mul_le_mul_of_nonneg_left h.left he.le]
  change BoundaryLog.delta (vertex m F d p) c r = Complex.log (1+ratio (vertex m F d p) c r)
  unfold BoundaryLog.delta ratio
  rw [show (r:ℂ)-vertex m F d p*c = (r:ℂ)-c+v by unfold v;ring]
  exact BoundaryLog.small_shift h₁ h₂

end
end VortexM2.Wisteria
