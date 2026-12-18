import VortexM2.WisteriaForm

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


theorem price (h : Small u C r) (hc : ‖C‖ = 1) (hu : ‖u‖ ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/60))
    (ht : ‖1-u‖ ≤ 2*e) (hg : 1-u = (e:ℂ)*T) :
    ‖Clover.core e u C r-term e T (fun n => (e:ℂ)^n*(C^2*(C/((r:ℂ)-C))^n))‖ ≤ 1/10^18 := by
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ (series 31 u C r) (estimate u C r)).trans
    (add_le_add (log_error h hc hu hr) le_rfl)
  rw [rest h,norm_neg] at ha
  have hh := ha.trans (add_le_add le_rfl (rest_bound hc h.size
    (show ‖1-u‖ ≤ 1 by linarith only [he.2,ht])))
  rw [estimate,hg,form,Clover.normalized he.1 h.ne,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos he.1] at hh
  rw [hg] at ht
  apply le_of_mul_le_mul_left _ he.1
  linarith only [hh,ht,he.1]

theorem model (hp : Profile m F M) (h : Band d x) (p : Bool) :
    ‖Clover.branch m 0 F d (vertex m F d p) x-
      term (d/m) (shift m F d p) (scaled x (moments m F (d*x)))‖ ≤ 1/10^18 := by
  have hr : rad m (F (d*x)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans
      (BoundaryLog.radius m (hp.graph.frame.cap _ h.phase).1)⟩
  rw [← scale_law hp h]
  exact price (h.small hp p) (Ash.direction_norm _ _ _) (Lime.vertex_norm hp h.win.full.phase p)
    hr (h.win.ratio hp.order.1) (h.outer_diff hp p) (Cotinus.gap hp h.win p)

theorem pointwise (hp : Profile m F M) (h : Band d x) :
    |main m F d x-(mix (d/m) (vector m F d) (scaled x (moments m F (d*x)))).re| ≤ 2/10^18 := by
  have hh := Elm.split_pair (model hp h false) (model hp h true)
  exact hh.trans (by norm_num)

end
end VortexM2.Wisteria
