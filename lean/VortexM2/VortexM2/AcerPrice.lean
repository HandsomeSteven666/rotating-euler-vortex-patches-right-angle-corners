import VortexM2.AcerTail

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def branch (e : ℝ) (c T R : ℂ) :=
  c^2*((e:ℂ)*T^2*first R+(e:ℂ)^2*T^3*next R)

theorem price (hc : ‖C‖ = 1) (hl : C.re ≤ 0) (hu : ‖u‖ ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (9/10^9))
    (ht : ‖1-u‖ ≤ 3*e) (hg : 1-u = (e:ℂ)*T) :
    ‖Clover.core e u C r-branch e C T (C/((r:ℂ)-C))‖ ≤ 1/10^20 := by
  have hn := Elm.separated hc hl hr.1
  have ha : ‖1-u‖ ≤ 1/4 := by linarith only [ht,he.2]
  have h : Small u C r := by
    apply BoundaryLog.supported hr.1 zero_lt_one (fun _ => Elm.separated hc hl)
    rwa [norm_mul,hc,mul_one]
  have hh := remainder h hc hu hr hn ha
  have hs : ∀ R, series3 C (1-u) R = (e:ℂ)*branch e C T R := by
    intro R
    rw [hg,series3,branch]
    ring
  rw [Clover.normalized he.1 h.ne,hs,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos he.1] at hh
  apply le_of_mul_le_mul_left _ he.1
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 4)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1.le he.2 3) he.1.le,he.1]

def quotient (m k : ℕ) (F : ℝ → ℝ) (s : ℝ) :=
  Clover.direction m k s / ((rad m (F s):ℂ)-Clover.direction m k s)

theorem quadrant (hm : m ∈ Icc 2 3) (hk : k ∈ Ico 1 m) (hs : band s) :
    (Clover.direction m k s).re ≤ 0 :=
  Elm.other_side hm hk ⟨hs.1.le,by linarith only [hs.2,Real.pi_gt_three]⟩

theorem model (hp : Profile m F M) (hd : tiny d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) (p : Bool) :
    ‖Clover.branch m k F d (vertex m F d p) x-
      branch (d/m) (Clover.direction m k (d*x)) (shift m F d p) (quotient m k F (d*x))‖ ≤
        1/10^20 := by
  have hs := hd.inner hx
  have hr : rad m (F (d*x)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans
      (BoundaryLog.radius m (hp.graph.frame.cap _ hs.phase).1)⟩
  exact price (Ash.direction_norm _ _ _) (quadrant hp.order hk hs)
    (Lime.vertex_norm hp hd.phase p) hr (hd.ratio hp.order.1)
    (Lime.near hp hd.phase p) (gap hp hd p)

end
end VortexM2.Acer
