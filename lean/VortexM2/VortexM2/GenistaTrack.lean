import VortexM2.GenistaDeriv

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

theorem order (d : ℝ) (ha : Real.exp 2 ≤ a) (hab : a ≤ b) : time d b ≤ time d a :=
  sub_le_sub_left (Real.log_le_log ((Real.exp_pos _).trans_le ha) hab) _

theorem local_track (hp : Profile m F M) (hd : Cotinus.window d) (htop : Sap.time d ≤ 9) (hi : i < 7)
    (ha : Real.exp 2 ≤ a) (hb : b ≤ 96) (hab : a ≤ b) (hra : range i d a) (hrb : range i d b) :
    Track (main m F d) a b (primitive m F d i b-primitive m F d i a) (13/10^18*(b-a)) := by
  apply Track.step _ hab
  intro x hx
  have hs : Band d x := ⟨hd,htop,ha.trans hx.1,hx.2.trans hb⟩
  have ht : range i d x :=
    ⟨hrb.1.trans (order d hs.mem.1 hx.2),(order d ha hx.1).trans hra.2⟩
  exact ⟨_,deriv _ _ _ _ hs.xpos,accuracy hp hs hi ht⟩

theorem track (hp : Profile m F M) (hd : Cotinus.window d) (htop : Sap.time d ≤ 9) (hji : j ≤ i) (hi : i < 7)
    (ha : Real.exp 2 ≤ a) (hb : b ≤ 96) (hab : a ≤ b) (hra : range i d a) (hrb : range j d b) :
    Track (main m F d) a b (primitive m F d j b-primitive m F d i a) (13/10^18*(b-a)) := by
  induction i, hji using Nat.le_induction generalizing a with
  | base => exact local_track hp hd htop hi ha hb hab hra hrb
  | succ i hji ih =>
    let q := Real.exp (Sap.time d-knot (i+1))
    have hq : time d q = knot (i+1) := by rw [time,show q = Real.exp (Sap.time d-knot (i+1)) from rfl,Real.log_exp]; ring
    have h₁ : a ≤ q := by
      rw [show q = Real.exp (Sap.time d-knot (i+1)) from rfl,← Real.log_le_iff_le_exp
        ((Real.exp_pos 2).trans_le ha)]
      exact le_sub_comm.mp hra.1
    have h₂ : q ≤ b := by
      rw [show q = Real.exp (Sap.time d-knot (i+1)) from rfl,← Real.le_log_iff_exp_le
        (((Real.exp_pos 2).trans_le ha).trans_le hab)]
      exact sub_le_comm.mp (hrb.2.trans (Sap.knot_mono.monotone (by omega)))
    have hl : range (i+1) d q := ⟨hq.ge,hq.le.trans (Sap.knot_mono.monotone (by omega))⟩
    have hr : range i d q := ⟨(Sap.knot_mono.monotone (by omega)).trans hq.ge,hq.le⟩
    have hh := Track.join h₁ h₂ (local_track hp hd htop hi ha (h₂.trans hb) h₁ hra hl)
      (ih (by omega) (ha.trans h₁) h₂ hr)
    rw [← adjacent hp.order (show i < 6 by omega) hq F,
      show ∀ u v w : ℝ, u-v+(w-u)=w-v by intros;ring,
      show (13:ℝ)/10^18*(q-a)+13/10^18*(b-q)=13/10^18*(b-a) by ring] at hh
    exact hh

end
end VortexM2.Genista
