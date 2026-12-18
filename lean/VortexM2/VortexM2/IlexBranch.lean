import VortexM2.IlexEdges

open Filter Set
namespace VortexM2.Ilex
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

theorem above (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let w := Oak.packet (Rowan.packet m y) 0 p
    ‖Elm.approx m F (Willow.phase y) p (w.p 96) (w.q 96)-hi m p y‖ ≤ 2/10^14 := by
  obtain ⟨_,_,_,_,hd,hh⟩ := values hp.order p hy
  simp only [Oak.packet,Oak.retime,Function.comp_apply,Rowan.packet,Rowan.witness]
  rw [upper_eq]
  exact upper_error (Yew.large hp hy) (Yew.direction hp hy p) hd (finalLog hp hy p)
    (Yew.constant hp hy p) hh hp.order hy

theorem below (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Fir.one m F (Willow.phase y) (Reed.packet m 3 y) (Larch.packet m false y) p-
      lo m p y/8‖ ≤ 1/10^14 := by
  obtain ⟨hd,hh,hb,hk,_,_⟩ := values hp.order p hy
  simp only [Fir.one,Oak.packet,Oak.retime,Function.comp_apply,Reed.packet,Reed.witness,
    Larch.packet,Larch.witness]
  rw [lower_eq]
  exact lower_error (Yew.small hp hy) (Yew.direction hp hy p) hd hb (delta_ok hp hy p)
    (Yew.constant hp hy p) hh hk hp.order hy

theorem result (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Reed.result m F y-output m y| ≤ 61/10^15 := by
  have ht := Elm.split_pair (above hp hy false) (above hp hy true)
  have hl := Elm.split_pair (below hp hy false) (below hp hy true)
  have hb := Yew.bottom hp hy (Willow.phase y)
  rw [Reed.result,Fir.output,Hazel.phase,← Willow.phase_eq,zero_add,zero_add,output,
    Elm.top,Fir.correction,abs_le]
  rw [abs_le] at ht hl hb
  constructor <;> linarith only [ht.1,ht.2,hl.1,hl.2,hb.1,hb.2]

end
end VortexM2.Ilex
