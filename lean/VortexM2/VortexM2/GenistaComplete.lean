import VortexM2.GenistaTrack

open Filter Set
namespace VortexM2.Genista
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
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Wisteria (Band scaled mix orient moments)
open Laburnum (liftP rateP atX rate)
open Sorbus (time)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

open Laburnum (range)

theorem log96 : 4 < Real.log 96 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 4).trans_lt (by norm_num)

theorem reach (ht : Sap.time d ∈ Icc (Real.log 96) 9) :
    ∃ k ∈ Icc 4 5, range k d (Real.exp 2) := by
  have he : time d (Real.exp 2) = Sap.time d-2 := by rw [time,Real.log_exp]
  rcases le_or_gt (Sap.time d-2) 4 with h|h
  · refine ⟨4,by decide,?_⟩
    rw [Laburnum.range,he]
    norm_num [knot]
    constructor <;> linarith only [ht.1,h,log96]
  refine ⟨5,by decide,?_⟩
  rw [Laburnum.range,he]
  norm_num [knot]
  constructor <;> linarith only [ht.2,h]

theorem ordered (hl : range k d (Real.exp 2)) (hr : range j d 96) : j ≤ k := by
  by_contra! hn
  have ht := hl.2.trans ((Sap.knot_mono.monotone (show k+1 ≤ j by omega)).trans hr.1)
  rw [time,time,Real.log_exp] at ht
  linarith only [ht,log96]

theorem far (hp : Profile m F M) (hd : Cotinus.window d)
    (ht : Sap.time d ∈ Icc (Real.log 96) 9) (hk : k ∈ Icc 4 5)
    (hl : range k d (Real.exp 2)) (hr : range j d 96) :
    Track (main m F d) (Real.exp 2) 96
      (primitive m F d j 96-primitive m F d k (Real.exp 2)) (13/10^16) := by
  have he : Real.exp 2 ≤ 96 := (Real.le_log_iff_exp_le (by norm_num)).mp Graded.ninety_six.1
  have hh := track hp hd ht.2 (ordered hl hr) (by have := hk.2;omega) le_rfl le_rfl he hl hr
  apply hh.round
  rw [sub_self,abs_zero,add_zero]
  linarith only [Real.exp_pos 2]

def correction (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (j k : ℕ) :=
  primitive m F d j 96-primitive m F d k (Real.exp 2)+Laburnum.primitive m F d j 96

theorem reduced (hp : Profile m F M) (hd : Cotinus.window d)
    (ht : Sap.time d ∈ Icc (Real.log 96) 9)
    (hw : Track (main m F d) start (Real.exp 2) s a)
    (hj : j < 6) (hr : range j d 96) (hk : k ∈ Icc 4 5) (hl : range k d (Real.exp 2)) :
    Track (ray m F d) start 96 (s+correction m F d j k) (a+53/10^16) := by
  have he : Real.exp 2 ≤ 96 := (Real.le_log_iff_exp_le (by norm_num)).mp Graded.ninety_six.1
  have hn : start ≤ Real.exp 2 := le_trans (by norm_num [Lime.start] : start ≤ 1)
    (Real.one_le_exp (by norm_num))
  have hh := Track.join hn he hw (far hp hd ht hk hl hr)
  have hz := Sorbus.attach (G:=ray m F d) hh (Laburnum.other hp hd ht hj hr)
  rw [add_assoc s,add_assoc a,show (13:ℝ)/10^16+4/10^15 = 53/10^16 by norm_num] at hz
  exact hz

theorem middle (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1)
    (hw : Track (main m F (Limit.angle (place i y))) start (Real.exp 2) s a) :
    let d := Limit.angle (place i y)
    ∃ j < 6, ∃ k ∈ Icc 4 5, range j d 96 ∧ range k d (Real.exp 2) ∧
      Track (ray m F d) start (ceiling d) (s+correction m F d j k) (a+53/10^16) := by
  have hd := Cotinus.later hi.1 hy
  have ht := Laburnum.span hi hy
  obtain ⟨k,hk,hl⟩ := reach ht
  obtain ⟨j,hj,hr⟩ := (Laburnum.reach ht).2
  refine ⟨j,hj,k,hk,hr,hl,?_⟩
  rw [hd.full.ceiling_eq]
  exact reduced hp hd ht hw hj hr hk hl

end
end VortexM2.Genista
