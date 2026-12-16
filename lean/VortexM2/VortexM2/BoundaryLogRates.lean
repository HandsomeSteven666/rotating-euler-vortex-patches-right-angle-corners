import VortexM2.BoundaryLogWidthBands

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open Moments (mid)

def FitsRate (d : ℝ) (n : ℕ) :=
  0 < n ∧ ∀ a h : ℝ, 0 < h → mid a h ≤ top d →
    (n:ℝ)*h ≤ room d (mid a h) → Width d a h

theorem budget4 (hd : 1/2^24 ≤ d) :
    8/4^64*(2^24/d^2) ≤ densityCost d := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8/4^64*2^24*96)/d := by field_simp;ring
    _ ≤ _ := by rw [div_le_iff₀ hp,ruleCost];linarith only [hd]

theorem wide_rate (hd : 1/2^24 ≤ d) : FitsRate d 320 := by
  refine ⟨by decide,?_⟩
  intro a h hh _ hw
  refine ⟨4, by norm_num, ?_, budget4 hd⟩
  norm_num only [Nat.cast_ofNat] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right (aperture_range (mid a h)).2 hh.le]

theorem narrow_rate (hd : d ≤ 1/1024) (hn : 0 < n)
    (hr : 2 ≤ R) (he : 8/R^64*(2^24/d^2) ≤ densityCost d) (hs : 8*(R+1) ≤ n) :
    FitsRate d n := by
  refine ⟨hn,?_⟩
  intro a h hh hc hw
  refine ⟨R,hr,?_,he⟩
  have hl : mid a h ≤ 1/8 := (hc.trans (min_le_left _ _)).trans (by linarith only [hd])
  rw [aperture,if_pos hl]
  linarith only [hw,mul_le_mul_of_nonneg_right hs hh.le]

theorem default_rate (ha : 1/2^300 ≤ d/2^100) : FitsRate d 320 := by
  rcases le_total d (1/1024) with hd|hd
  · exact narrow_rate hd (by decide) (by norm_num) (disc_budget ha) (by norm_num)
  exact wide_rate (le_trans (by norm_num) hd)

end
end VortexM2.BoundaryLog
