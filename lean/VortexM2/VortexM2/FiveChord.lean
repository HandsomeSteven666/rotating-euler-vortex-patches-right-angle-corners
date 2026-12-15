import VortexM2.FiveAngular

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem weight_gap (a b : ℝ) : (∫ y in a..b, weight 5 y) = height 5 b - height 5 a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dh (by decide : 1 ≤ 5) x)
    ((weight_cont 5).intervalIntegrable _ _)

theorem hmono : Monotone (height 5) := by
  intro a b hab
  rw [← sub_nonneg,← weight_gap]
  exact intervalIntegral.integral_nonneg hab (fun _ _ => (Vertical.wpos _ _).le)

def gain (d s : ℝ) := vertical d roof s - vertical d level s

theorem chord (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hz : z ∈ Icc level roof) :
    shift * vertical d z s ≤ shift * vertical d level s +
      (height 5 z-height 5 level)*gain d s := by
  rcases hz.2.eq_or_lt with h|h
  · rw [h,shift,gain]
    exact le_of_eq (by ring)
  have hm := raw_increasing hd hs
  have hi := diff_int hd hs hr
  have hj := (weight_cont 5).intervalIntegrable (μ := volume)
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo hz.1 (hi _ _)
    ((hj _ _).const_mul (2*raw d s z)) (by
      intro y hy
      rw [raw_eq]
      have he := hm ⟨hy.1.le,hy.2.trans h⟩ ⟨hz.1,h⟩ hy.2.le
      linarith only [mul_le_mul_of_nonneg_left he (Vertical.wpos 5 y).le])
  have h₂ := intervalIntegral.integral_mono_on_of_le_Ioo hz.2
    ((hj _ _).const_mul (2*raw d s z)) (hi _ _) (by
      intro y hy
      rw [raw_eq]
      have he := hm ⟨hz.1,h⟩ ⟨hz.1.trans hy.1.le,hy.2⟩ hy.1.le
      linarith only [mul_le_mul_of_nonneg_left he (Vertical.wpos 5 y).le])
  rw [intervalIntegral.integral_const_mul,weight_gap] at h₁ h₂
  have hl := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hmono hz.2))
  have hu := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hmono hz.1))
  unfold shift gain vertical
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 z) (hi z roof),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 level) (hi level z)]
  linarith only [hl,hu]

end
end VortexM2.Five
