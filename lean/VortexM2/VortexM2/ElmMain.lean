import VortexM2.ElmTransfer

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {w v : Packet} {ε δ : ℝ}

def value (m : ℕ) (F : ℝ → ℝ) (w : Packet) (d x : ℝ) := Ash.branch m 0 F d x w

theorem segment (hp : Profile m F M) (hd : late d)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ 96)
    (hc : ∀ x ∈ Icc a b, ∀ p, Ash.Check (w 0 p) m 0 (Sepal.source m) F d x p ε δ) :
    Track (main m F d) a b (value m F w d b-value m F w d a)
      (2*(ε*Lime.budget a+δ)*(b-a)) := by
  apply Track.step _ hab
  intro x hx
  have ht : x ∈ Icc Clover.floor (ceiling d) := by
    rw [hd.ceiling_eq]
    exact Icc_subset_Icc (Lime.begins.trans ha) hb hx
  apply Lime.pair_bound (pack:=Maple.scaled m d (Ash.packAt m d w)) (k:=0)
    (Lime.budget_mono hx.1) hp hd.phase ht
  exact fun p => Maple.sound hp.graph hd.phase ht
    (Ash.sound hp.order.1 hd.1 (Clover.floor_pos.trans_le ht.1) (hc x hx p))

theorem seam (hp : Profile m F M) (hd : late d)
    (hx : x ∈ Icc start 96) (he : ∀ p, Ash.cost m 0 F d x p (w 0 p) (v 0 p) ≤ ε) :
    |value m F w d x-value m F v d x-Ash.term m 0 d x w v| ≤ 2*(ε*2^15) := by
  have ht : x ∈ Icc Clover.floor (ceiling d) := by
    rw [hd.ceiling_eq]
    exact Icc_subset_Icc Lime.begins le_rfl hx
  have hh := Ash.jump hp.graph hd.phase ht 0 false (he false)
  have hl := Ash.jump hp.graph hd.phase ht 0 true (he true)
  rw [value,value,Ash.branch,Ash.branch,Ash.term,← Complex.sub_re,← Complex.sub_re,
    add_sub_add_comm,Ash.flux,mul_add,add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hh hl))

def Early (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i < 8, ∀ x ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i x)
    Track (ray m F d) start (ceiling d) (table m i x) (79/10^14)

def Late (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i ∈ Ico (8:ℕ) 10, ∀ x ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i x)
    Track (main m F d) start 96 (table m i x) (55/10^14)

theorem core (hp : Profile m F M) (he : Early m F) (hl : Late m F) : Lime.Core m F := by
  intro i hi x hx
  rcases lt_or_ge i 8 with hu|hu
  · exact he i hu x hx
  exact transfer hp (later hu hx) (hl i ⟨hu,hi⟩ x hx)

end
end VortexM2.Elm
