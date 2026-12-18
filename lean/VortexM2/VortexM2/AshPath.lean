import VortexM2.AshSeam

open Filter Set
namespace VortexM2.Ash
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Complex (I)
open Maple (scale)
open Lens (root)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {v w l r₀ : Packet} {ε δ η : ℝ}

def Path (m : ℕ) (F : ℝ → ℝ) (d a b : ℝ) (v w : Packet) (y ε : ℝ) :=
  Clover.Track (Clover.ray m F d) a b (value m F w d b-value m F v d a+y) ε

theorem segment (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : Clover.floor ≤ a) (hab : a ≤ b) (hb : b ≤ Clover.ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, Check (w k p) m k P F d x p ε δ) :
    Path m F d a b w w 0 (m*(2*(ε*2^15+δ))*(b-a)) := by
  rw [Path,add_zero]
  exact certify hg hd ha hab hb hc

theorem append (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Path m F d a b v l s ε) (hr : Path m F d b c r₀ w t δ)
    (he : |value m F l d b-value m F r₀ d b-y| ≤ η) :
    Path m F d a c v w (s+t+y) (ε+δ+η) := by
  apply (Clover.Track.join hab hbc hl hr).round
  refine add_le_add le_rfl ?_
  convert he using 2
  ring

theorem join (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hb : b ∈ Icc Clover.floor (Clover.ceiling d)) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Path m F d a b v l s ε) (hr : Path m F d b c r₀ w t δ)
    (he : seam m F d b l r₀ η) :
    Path m F d a c v w (s+t+correction m d b l r₀) (ε+δ+m*(2*(η*2^15))) :=
  append hab hbc hl hr (seam_error hg hd hb he)

theorem match_at (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hb : b ∈ Icc Clover.floor (Clover.ceiling d)) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Path m F d a b v l s ε) (hr : Path m F d b c r₀ w t δ)
    (he : ∀ k < m, ∀ p, (l k p).p b = (r₀ k p).p b) :
    Path m F d a c v w (s+t+correction m d b l r₀) (ε+δ) := by
  simpa only [zero_mul,mul_zero,add_zero] using
    join hg hd hb hab hbc hl hr (seam_exact _ _ _ _ he)

theorem finish (h : Path m F (Limit.angle (place i x)) Clover.floor
    (Clover.ceiling (Limit.angle (place i x))) v w s ε)
    (he : let d := Limit.angle (place i x)
          ε+|value m F w d (Clover.ceiling d)-value m F v d Clover.floor+s-table m i x|
            ≤ 9/10^13) :
    Clover.Target m F i x := Clover.Track.round h he

end
end VortexM2.Ash
