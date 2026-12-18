import VortexM2.LaburnumDeriv

open Filter Set
namespace VortexM2.Laburnum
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

open Sorbus (time layer)
open Cotinus (window)
def range (i : ℕ) (d x : ℝ) := time d x ∈ Icc (knot i) (knot (i+1))

theorem order (d : ℝ) (ha : start ≤ a) (hab : a ≤ b) : time d b ≤ time d a :=
  sub_le_sub_left (Real.log_le_log ((show 0 < start by norm_num [Lime.start]).trans_le ha) hab) _

theorem local_track (hp : Profile m F M) (hd : window d) (hi : i < 9)
    (ha : start ≤ a) (hb : b ≤ 96) (hab : a ≤ b) (hra : range i d a) (hrb : range i d b) :
    Track (layer m F d) a b (primitive m F d i b-primitive m F d i a) (6/10^18*(b-a)) := by
  apply Track.step _ hab
  intro x hx
  have hs : x ∈ Icc start 96 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hn := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hs.1
  have ht : range i d x :=
    ⟨hrb.1.trans (order d hs.1 hx.2),(order d ha hx.1).trans hra.2⟩
  have he : Sap.time (d*x) = time d x := Aspen.time_scale hd.1 hn
  have hh := valid hp hd hs hi (he.symm ▸ ht)
  rw [he] at hh
  exact ⟨_,deriv _ _ _ _ hn,hh⟩

theorem track (hp : Profile m F M) (hd : window d) (hji : j ≤ i) (hi : i < 9)
    (ha : start ≤ a) (hb : b ≤ 96) (hab : a ≤ b) (hra : range i d a) (hrb : range j d b) :
    Track (layer m F d) a b (primitive m F d j b-primitive m F d i a) (6/10^18*(b-a)) := by
  induction i, hji using Nat.le_induction generalizing a with
  | base => exact local_track hp hd hi ha hb hab hra hrb
  | succ i hji ih =>
    let q := Real.exp (Sap.time d-knot (i+1))
    have hq : time d q = knot (i+1) := by rw [time,show q = Real.exp (Sap.time d-knot (i+1)) from rfl,Real.log_exp]; ring
    have h₁ : a ≤ q := by
      rw [show q = Real.exp (Sap.time d-knot (i+1)) from rfl,← Real.log_le_iff_le_exp
        ((show 0 < start by norm_num [Lime.start]).trans_le ha)]
      exact le_sub_comm.mp hra.1
    have h₂ : q ≤ b := by
      rw [show q = Real.exp (Sap.time d-knot (i+1)) from rfl,← Real.le_log_iff_exp_le
        (((show 0 < start by norm_num [Lime.start]).trans_le ha).trans_le hab)]
      exact sub_le_comm.mp (hrb.2.trans (Sap.knot_mono.monotone (by omega)))
    have hl : range (i+1) d q := ⟨hq.ge,hq.le.trans (Sap.knot_mono.monotone (by omega))⟩
    have hr : range i d q := ⟨(Sap.knot_mono.monotone (by omega)).trans hq.ge,hq.le⟩
    have hh := Track.join h₁ h₂ (local_track hp hd hi ha (h₂.trans hb) h₁ hra hl)
      (ih (by omega) (ha.trans h₁) h₂ hr)
    rw [← adjacent hp.order (show i < 8 by omega) hq F,
      show ∀ u v w : ℝ, u-v+(w-u)=w-v by intros;ring,
      show (6:ℝ)/10^18*(q-a)+6/10^18*(b-q)=6/10^18*(b-a) by ring] at hh
    exact hh

end
end VortexM2.Laburnum
