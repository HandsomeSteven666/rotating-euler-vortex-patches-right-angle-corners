import VortexM2.AraliaForm

open Filter Set
namespace VortexM2.Aralia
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

set_option exponentiation.threshold 4096

def finalHi (m : ℕ) (p : Bool) (y : ℝ) := factor m true y*hi m p y
def finalLo (m : ℕ) (p : Bool) (y : ℝ) := factor m false y*lo m p y
def finalHiCode (m : ℕ) (p : Bool) := (pair (unit m true)).times (hiCode m p)
def finalLoCode (m : ℕ) (p : Bool) := (pair (unit m false)).times (loCode m p)

theorem high_ok (m : ℕ) (p : Bool) :
    Represents (finalHiCode m p) (2^618) (finalHi m p) := by
  rw [show (2:ℝ)^618 = 2^103*2^515 by norm_num]
  exact (pair_ok _).times (hi_ok m p)

theorem low_ok (m : ℕ) (p : Bool) :
    Represents (finalLoCode m p) (2^618) (finalLo m p) := by
  rw [show (2:ℝ)^618 = 2^103*2^515 by norm_num]
  exact (pair_ok _).times (lo_ok m p)

def output (m : ℕ) (y : ℝ) :=
  (finalHi m false y+finalHi m true y).re+(finalLo m false y/8+finalLo m true y/8).re

def total (m : ℕ) :=
  add (mul (add (finalHiCode m false) (finalHiCode m true)) 8)
    (add (finalLoCode m false) (finalLoCode m true))

theorem above (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let w := Oak.packet (Aucuba.packet m 7 y) 0 p
    ‖Elm.approx m F (Sorbus.site y) p (w.p 96) (w.q 96)-finalHi m p y‖ ≤ 2/10^14 := by
  obtain ⟨_,_,_,_,hd,hh⟩ := values hp.order p hy
  simp only [Oak.packet,Oak.retime,Function.comp_apply,Aucuba.packet,Ginkgo.witness,
    Laurel.scale,if_true,Laurel.point,Flax.step,Ginkgo.inverse]
  rw [upper_eq]
  exact upper_error (Acacia.large hp hy) (Acacia.direction hp hy p) hd (finalLog hp hy p)
    (Acacia.constant hp hy p) hh hp hy

theorem below (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Fir.one m F (Sorbus.site y) (Aucuba.packet m 3 y) (Aucuba.packet m 4 y) p-
      finalLo m p y/8‖ ≤ 1/10^14 := by
  obtain ⟨hd,hh,hb,hk,_,_⟩ := values hp.order p hy
  simp only [Fir.one,Oak.packet,Oak.retime,Function.comp_apply,Aucuba.packet,Ginkgo.witness,
    Laurel.scale,if_neg (show 3 ≠ (7:ℕ) by decide),if_neg (show 4 ≠ (7:ℕ) by decide)]
  rw [lower_eq]
  exact lower_error (Acacia.small hp hy) (Acacia.direction hp hy p) hd hb (delta_ok hp hy p)
    (Acacia.constant hp hy p) hh hk hp hy

theorem result (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Acacia.result m F y-output m y| ≤ 61/10^15 := by
  have ht := Elm.split_pair (above hp hy false) (above hp hy true)
  have hl := Elm.split_pair (below hp hy false) (below hp hy true)
  have hb := Acacia.bottom hp hy (Sorbus.site y)
  rw [Acacia.result,Fir.output,zero_add,zero_add,output,
    Elm.top,Fir.correction,abs_le]
  rw [abs_le] at ht hl hb
  constructor <;> linarith only [ht.1,ht.2,hl.1,hl.2,hb.1,hb.2]

end
end VortexM2.Aralia
