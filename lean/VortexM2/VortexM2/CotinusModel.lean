import VortexM2.CotinusTail

open Filter Set
namespace VortexM2.Cotinus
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
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def branch (e : ℝ) (C T W : ℂ) := term e T (fun n => C^2*W^n)

theorem price (hc : ‖C‖ = 1) (hl : C.re ≤ 1/2) (hu : ‖u‖ ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/60))
    (ht : ‖1-u‖ ≤ 3*e) (hg : 1-u = (e:ℂ)*T) :
    ‖Clover.core e u C r-branch e C T (C/((r:ℂ)-C))‖ ≤ 1/10^19 := by
  have hh := rem_bound hc hl hu hr he ht hg
  have h := (fraction hc hl hr.1 he ht).1
  rw [Clover.normalized he.1 h.ne,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos he.1] at hh
  exact le_of_mul_le_mul_left hh he.1

theorem model (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) (p : Bool) :
    ‖Clover.branch m k F d (vertex m F d p) x-
      branch (d/m) (Clover.direction m k (d*x)) (shift m F d p) (quotient m k F (d*x))‖ ≤
        1/10^19 := by
  have hs := hd.inner hx
  have hr : rad m (F (d*x)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans
      (BoundaryLog.radius m (hp.graph.frame.cap _ hs).1)⟩
  exact price (Ash.direction_norm _ _ _) (quadrant hp.order hk hs)
    (Lime.vertex_norm hp hd.full.phase p) hr (hd.ratio hp.order.1)
    (Lime.near hp hd.full.phase p) (gap hp hd p)

end
end VortexM2.Cotinus
