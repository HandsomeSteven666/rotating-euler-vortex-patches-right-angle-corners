import VortexM2.CamelliaCompare

open Filter Set
namespace VortexM2.Camellia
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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)
open Cypress (code code_ok pair pair_ok first first_ok view)
open Platanus (turn turn_ok upper upper_ok endp delta delta_ok deltaCode deltaCode_ok finalLog)
theorem above (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let w := Oak.packet (Magnolia.packet m 7 y) 0 p
    ‖Elm.approx m F (Cassis.phase y) p (w.p 96) (w.q 96)-finalHi m p y‖ ≤ 2/10^14 := by
  obtain ⟨_,_,_,_,hd,hh⟩ := values hp.order p hy
  simp only [Oak.packet,Oak.retime,Function.comp_apply,Magnolia.packet,Ginkgo.witness,
    Laurel.scale,if_true,Laurel.point,Flax.step,Ginkgo.inverse]
  rw [upper_eq]
  exact upper_error (Tilia.large hp hy) (Tilia.direction hp hy p) hd (finalLog hp hy p)
    (Tilia.constant hp hy p) hh hp hy

theorem below (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Fir.one m F (Cassis.phase y) (Magnolia.packet m 3 y) (Magnolia.packet m 4 y) p-
      finalLo m p y/8‖ ≤ 1/10^14 := by
  obtain ⟨hd,hh,hb,hk,_,_⟩ := values hp.order p hy
  simp only [Fir.one,Oak.packet,Oak.retime,Function.comp_apply,Magnolia.packet,Ginkgo.witness,
    Laurel.scale,if_neg (show 3 ≠ (7:ℕ) by decide),if_neg (show 4 ≠ (7:ℕ) by decide)]
  rw [lower_eq]
  exact lower_error (Tilia.small hp hy) (Tilia.direction hp hy p) hd hb (delta_ok hp hy p)
    (Tilia.constant hp hy p) hh hk hp hy

theorem result (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Catalpa.result m F y-output m y| ≤ 61/10^15 := by
  have ht := Elm.split_pair (above hp hy false) (above hp hy true)
  have hl := Elm.split_pair (below hp hy false) (below hp hy true)
  have hb := Catalpa.bottom hp hy (Cassis.phase y)
  rw [Catalpa.result,Fir.output,zero_add,zero_add,output,
    Elm.top,Fir.correction,abs_le]
  rw [abs_le] at ht hl hb
  constructor <;> linarith only [ht.1,ht.2,hl.1,hl.2,hb.1,hb.2]

end
end VortexM2.Camellia
