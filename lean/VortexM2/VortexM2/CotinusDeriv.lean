import VortexM2.CotinusMix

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

open Ulmus (inner powerSum amplitude D₃ amplitude_eq)
open Acer (quotient denom)
open Lens (root)
open Prunus (target factor expr before)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}


theorem term_deriv {b : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ n, HasDerivAt (fun u => b u n) (c n) x) (e : ℝ) (T : ℂ) :
    HasDerivAt (fun u => term e T (b u)) (term e T c) x := by
  have h₁ := ((hb 1).sub ((hb 0).div_const 2)).const_mul ((e:ℂ)*T^2)
  unfold term
  refine h₁.add (HasDerivAt.sum (A:=fun j u => (e:ℂ)^(j+2)*(-T)^(j+3)*weight (j+1) (b u)) ?_)
  intro j _
  exact (((((hb (j+1)).div_const _).add ((hb (j+1+1)).div_const _)).const_mul 2).div_const
    (↑(j+1+2:ℕ):ℂ)).const_mul _

theorem mix_deriv {b : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ n, HasDerivAt (fun u => b u n) (c n) x) (e : ℝ) (U : ℂ) :
    HasDerivAt (fun u => mix e U (b u)) (mix e U c) x :=
  (term_deriv hb e (-Maple.pick false U)).add (term_deriv hb e (-Maple.pick true U))

theorem accuracy (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96)
    (hc : ‖Ulmus.inner m F (d*x)-V‖ ≤ 1/2^74) (hv : Residual m V B₁) :
    |ray m F d x-main m F d x-responseAt m F d B₁| ≤ 6/10^18 :=
  (response_error hp hd hx (stable hp.order (input hp (hd.inner hx) hc)
    (laws hp (hd.inner hx)) hv) (by norm_num)).trans (by norm_num)

end
end VortexM2.Cotinus
