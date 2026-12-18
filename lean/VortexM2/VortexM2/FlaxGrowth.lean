import VortexM2.FlaxData

open Filter Set
namespace VortexM2.Flax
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

open Stem (poly code first finish)
variable {q : Range}

def rateAt (q : Range) (x : ℝ) :=
  (terms 0 (lift q.digits)).derivative.eval x*(32/(q.span:ℝ))/2^120

def residual (q : Range) :=
  Block.test field 129 (2^22)
    (Block.plus field ((Frond.derivBlock field 64 (lift q.digits)).scale 64)
      ((code q.digits).scale (-q.span)))

def Good (q : Range) (e : ℝ) :=
  ∀ x ∈ Icc (-1:ℝ) 1, |poly q.digits x-step q x| ≤ e

theorem motion (hb : Box q) (hc : residual q = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |rateAt q x-poly q.digits x| ≤ 1/2^80 := by
  have h := ((Frond.exact_deriv (k:=field) (D:=64) (by decide)
    (Frond.length 65 q.digits)).scale 64).plus ((Stem.code_ok q.digits).scale (-q.span))
  have hh := h.bound hc hx
  push_cast at hh
  rw [abs_le] at hh
  rw [abs_le,rateAt,poly,lift]
  unfold poly lift at hh
  have hn := hb.pos
  have hs : 0 < (q.span:ℝ)*2^120*2^120 := by positivity
  constructor
  · field_simp
    rw [le_div_iff₀ hs]
    linarith only [hh.1,hb.span]
  field_simp
  rw [div_le_iff₀ hs]
  linarith only [hh.2,hb.span]

theorem good (hb : Box q) (hc : residual q = true)
    (he : 1/2^80 ≤ e) (hf : |(finish q.digits:ℝ)/2^120-Real.exp (hi q)| ≤ e) : Good q e := by
  let f := fun u => poly q.digits (coord q (-u))
  have hder (t : ℝ) : HasDerivAt f (-rateAt q (coord q (-t))) t := by
    have hd : HasDerivAt (fun s => coord q (-s)) (-(32/(q.span:ℝ))) t := by
      simpa [coord,neg_div] using (((((hasDerivAt_id' t).neg).const_mul (32:ℝ)).sub_const (q.mid:ℝ)).div_const
        (q.span:ℝ))
    convert (((terms 0 (lift q.digits)).hasDerivAt _).comp t hd).div_const ((2:ℝ)^120) using 1
    simp only [rateAt,mul_neg,neg_div]
  have ha : |f (-hi q)-1*Real.exp (- -hi q)| ≤ e := by
    simp only [f,neg_neg,one_mul,hi,hb.coordinate,poly,Sap.ends_right]
    exact hf
  intro x hx
  have hv := hb.interval hx
  have hh := Stem.compare hder (neg_le_neg hv.2) ha (by
    intro u hu
    have hz : -u ∈ Icc (lo q) (hi q) := by
      constructor <;> linarith only [hu.1,hu.2,hv.1]
    rw [show f u = poly q.digits (coord q (-u)) from rfl,neg_add_eq_sub,abs_sub_comm]
    exact (motion hb hc (hb.inside hz)).trans he)
  simpa only [f,neg_neg,hb.coordinate,one_mul,step] using hh

end
end VortexM2.Flax
