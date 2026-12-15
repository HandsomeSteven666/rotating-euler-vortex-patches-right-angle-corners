import VortexM2.LayerEnvelope

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

open Wall

def lossPoly (t : ℝ) :=
  4/10*t^2 + 234/1000*t^3 + 75/1000*t^4 + 18/1000*t^5 + 7/1000*t^6

def room (d : ℝ) := d^2/2*(1-d^2/24)^2

theorem loss_mono (ht : 0 ≤ t) (hu : t ≤ u) : lossPoly t ≤ lossPoly u := by
  unfold lossPoly
  linarith only [pow_le_pow_left₀ ht hu 2,pow_le_pow_left₀ ht hu 3,
    pow_le_pow_left₀ ht hu 4,pow_le_pow_left₀ ht hu 5,pow_le_pow_left₀ ht hu 6]

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def poly1 : Poly :=
  [6530682470400, -6970019291136, -986708760576,
   781050733056, -147659138176, 217733370624,
   -129359870640, 33049668960, -4272877224,
   279534024, -7411887]

theorem range1 (hd : d ∈ Icc 0 (4/5)) :
    lossPoly (cap 1 d) ≤ room d := by
  have hs : scan poly1 0 5 4 = true := by decide +kernel
  have hh := scan_ok hs (by decide) (by decide) (z := d) (by norm_num at *; exact hd)
  rw [Int.cast_zero] at hh
  have he : d^2 * val poly1 d =
      65306824704000 * (room d-lossPoly (cap 1 d)) := by
    norm_num [poly1,val,room,lossPoly,cap]
    ring
  linarith only [he,mul_nonneg (sq_nonneg d) hh]

def poly2 : Poly :=
  [11494001147904000000, -4407890070380544000, -1153222812893184000,
   504984431023902720, -77260391169922048, 107978165464587264,
   -66343285953362880, 17341620651875520, -2263708057121280,
   148555841248584, -3938980639167]

theorem range2 (hd : d ∈ Icc 0 (4/2)) :
    lossPoly (cap (9/10) d) ≤ room d := by
  have hs : scan poly2 0 2 4 = true := by decide +kernel
  have hh := scan_ok hs (by decide) (by decide) (z := d) (by norm_num at *; exact hd)
  rw [Int.cast_zero] at hh
  have he : d^2 * val poly2 d =
      65306824704000000000 * (room d-lossPoly (cap (9/10) d)) := by
    norm_num [poly2,val,room,lossPoly,cap]
    ring
  linarith only [he,mul_nonneg (sq_nonneg d) hh]

def poly3 : Poly :=
  [881903360802816000000, -216299148163743744000, -81691439502925824000,
   25143587400620113920, -3283807384050552832, 4719595931056613376,
   -2949901482677022720, 781700731997834880, -102626570956195440,
   6747271792147656, -178904933882703]

theorem range3 (hd : d ∈ Icc 0 (22/7)) :
    lossPoly (cap (17/20) d) ≤ room d := by
  have hs : scan poly3 0 7 22 = true := by decide +kernel
  have hh := scan_ok hs (by decide) (by decide) (z := d) (by norm_num at *; exact hd)
  rw [Int.cast_zero] at hh
  have he : d^2 * val poly3 d =
      4179636781056000000000 * (room d-lossPoly (cap (17/20) d)) := by
    norm_num [poly3,val,room,lossPoly,cap]
    ring
  linarith only [he,mul_nonneg (sq_nonneg d) hh]

theorem room_bot (hd : d ∈ Ioc 0 Real.pi) (ht : 0 ≤ Cell.bot m d) :
    lossPoly (Cell.bot m d) ≤ room d := by
  obtain ⟨h1,h2,h3⟩ := three_caps m hd
  rcases le_or_gt d (4/5) with h|h
  · exact (loss_mono ht h1).trans (range1 ⟨hd.1.le,h⟩)
  rcases le_or_gt d 2 with hu|hu
  · exact (loss_mono ht (h2 h.le)).trans (range2 ⟨hd.1.le,by linarith⟩)
  exact (loss_mono ht (h3 hu.le)).trans (range3 ⟨hd.1.le,by linarith [hd.2,Real.pi_lt_d4]⟩)

theorem cos_room (hd : d ∈ Ioc 0 Real.pi) : Real.cos d ≤ 1-room d := by
  have h0 := hd.1
  have h1 : 0 ≤ d/2-(d/2)^3/6 := by
    have hu : d ≤ 4 := by linarith [hd.2,Real.pi_lt_d2]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hu 2) h0.le,h0]
  have hh := pow_le_pow_left₀ h1 (sin_cubic_lower (half_pos h0).le) 2
  have h2 := Real.cos_two_mul (d/2)
  rw [show 2*(d/2) = d by ring] at h2
  unfold room
  linarith only [h2,hh,Real.sin_sq_add_cos_sq (d/2)]

end
end VortexM2.Layer
