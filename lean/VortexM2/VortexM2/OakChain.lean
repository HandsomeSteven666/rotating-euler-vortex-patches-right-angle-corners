import VortexM2.OakSegment

open Filter Set
namespace VortexM2.Oak
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {l r₀ w v : Packet} {ε δ η : ℝ}

def value (m : ℕ) (F : ℝ → ℝ) (w : Packet) (d x : ℝ) :=
  Elm.value m F (packet w) d x

def Chain (m : ℕ) (F : ℝ → ℝ) (d a b : ℝ) (v w : Packet) (y ε : ℝ) :=
  Track (main m F d) a b (value m F w d b-value m F v d a+y) ε

def tolerance : ℝ := 2*((1/2^59)*630+1/2^52)

def Piece (m : ℕ) (F : ℝ → ℝ) (d a b : ℝ) (w : Packet) :=
  ∀ x ∈ Icc a b, ∀ p, Check (w 0 p) m 0 F d x p (1/2^59) (1/2^52)

theorem single (hp : Profile m F M) (hd : late d)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ 96) (hc : Piece m F d a b w) :
    Chain m F d a b w w 0 (loss a b tolerance) := by
  have hh := segment hp hd ha hab hb (by norm_num : (0:ℝ) ≤ 1/2^59)
    (by norm_num : (0:ℝ) ≤ 1/2^52) hc
  rw [Chain,add_zero]
  apply hh.round
  rw [value,value,sub_self,abs_zero,add_zero,loss,loss]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold tolerance; linarith only [Lime.budget_cap a]) (by norm_num))
    (sub_nonneg.mpr (Real.log_le_log (Clover.floor_pos.trans_le
      (Lime.begins.trans ha)) hab))

theorem join (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Chain m F d a b v l s ε) (hr : Chain m F d b c r₀ w t δ)
    (he : |value m F l d b-value m F r₀ d b-y| ≤ η) :
    Chain m F d a c v w (s+t+y) (ε+δ+η) := by
  apply (Track.join hab hbc hl hr).round
  refine add_le_add le_rfl ?_
  convert he using 2
  ring

theorem smooth (hp : Profile m F M) (hd : late d)
    (hb : b ∈ Icc start 96) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Chain m F d a b v l s ε) (hr : Chain m F d b c r₀ w t δ)
    (he : ∀ p, Ash.cost m 0 F d b p (packet l 0 p) (packet r₀ 0 p) ≤ η) :
    Chain m F d a c v w (s+t+Ash.term m 0 d b (packet l) (packet r₀)) (ε+δ+2*(η*2^15)) :=
  join hab hbc hl hr (Elm.seam hp hd hb he)

theorem split_join (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Chain m F d a b v l s ε) (hr : Chain m F d b c r₀ w t δ) :
    Chain m F d a c v w (s+t+(value m F l d b-value m F r₀ d b)) (ε+δ) := by
  simpa only [add_zero] using join hab hbc hl hr
    (show |value m F l d b-value m F r₀ d b-(value m F l d b-value m F r₀ d b)| ≤ 0 by
      rw [sub_self,abs_zero])

theorem combine (a b c ε : ℝ) : loss a b ε + loss b c ε = loss a c ε := by
  unfold loss
  ring

theorem total : loss start 96 tolerance ≤ 12/10^14 := by
  have hl := Graded.ninety_six.2
  rw [loss,start,one_div,Real.log_inv,Real.log_pow,tolerance]
  push_cast
  linarith only [hl,Real.log_two_lt_d9]

end
end VortexM2.Oak
