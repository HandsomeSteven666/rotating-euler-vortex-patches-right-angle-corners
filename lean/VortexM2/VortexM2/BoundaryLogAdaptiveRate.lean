import VortexM2.BoundaryLogRates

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
theorem budget8 (hd : 1/2^88 ≤ d) :
    8/8^64*(2^24/d^2) ≤ densityCost d := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8/8^64*2^24*96)/d := by field_simp;ring
    _ ≤ _ := by rw [div_le_iff₀ hp,ruleCost];linarith only [hd]

theorem budget16 (hd : 1/2^152 ≤ d) :
    8/16^64*(2^24/d^2) ≤ densityCost d := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8/16^64*2^24*96)/d := by field_simp;ring
    _ ≤ _ := by rw [div_le_iff₀ hp,ruleCost];linarith only [hd]

theorem budgetStrait (hd : 1/2^10 ≤ d) :
    8/(7/2)^64*(2^24/d^2) ≤ densityCost d := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8/(7/2)^64*2^24*96)/d := by field_simp;ring
    _ ≤ _ := by rw [div_le_iff₀ hp,ruleCost];linarith only [hd]


def rate (d : ℝ) : ℕ :=
  if d ≤ 1/1024 then
    if 1/2^24 ≤ d then 40 else
    if 1/2^88 ≤ d then 72 else
    if 1/2^152 ≤ d then 136 else 264
  else 288

theorem rate_le (d : ℝ) : rate d ≤ 288 := by
  unfold rate
  split_ifs <;> decide

theorem rate_fits (ha : 1/2^300 ≤ d/2^100) : FitsRate d (rate d) := by
  unfold rate
  split_ifs with hd h1 h2 h3
  · exact narrow_rate hd (by decide) (by norm_num) (budget4 h1) (by norm_num)
  · exact narrow_rate hd (by decide) (by norm_num) (budget8 h2) (by norm_num)
  · exact narrow_rate hd (by decide) (by norm_num) (budget16 h3) (by norm_num)
  · exact narrow_rate hd (by decide) (by norm_num) (disc_budget ha) (by norm_num)
  refine ⟨by decide,?_⟩
  intro a h hh _ hw
  have hl : 1/2^10 ≤ d := by linarith only [not_le.mp hd]
  refine ⟨7/2,by norm_num,?_,budgetStrait hl⟩
  norm_num only [Nat.cast_ofNat] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right (aperture_range (mid a h)).2 hh.le]

end
end VortexM2.BoundaryLog
