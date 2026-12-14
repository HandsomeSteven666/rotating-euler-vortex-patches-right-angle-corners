import VortexM2.TipCone

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem scaled {k K a : ℝ} (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hy : InWall m s y) (hK : 0 ≤ K)
    (hN : a*s^2 ≤ kernelN s y)
    (hr : k*kernelN s y ≤ 37/25*y*s)
    (he : 2*err d t y ≤ K*a*d^2) :
    k*d/s - K*d^2/s^2 ≤ delta d t s y := by
  have hp := hs.1.1
  have hn := (translated (t := t) (y := y) hd hs).1
  have hl : kernelN s y * (k*d/s) ≤ 2*y*t := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hr hd.1.le,
      mul_le_mul_of_nonneg_left ht.1 (mul_nonneg (box hy).1 hp.le)]
  have hu : 2*err d t y ≤ kernelN s y * (K*d^2/s^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s),
      mul_le_mul_of_nonneg_left hN (mul_nonneg hK (sq_nonneg d))]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hl,hu,step hd ht hs (box hy).1]

theorem annulus (hm : 5 ≤ m) (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hs' : s ≤ 1/100) (hy : InWall m s y) :
    139/100*d/s-7/2*d^2/s^2 ≤ weight m y * delta d t s y := by
  have hn : s ∈ Ioc 0 (1/100) := ⟨hs.1.1,hs'⟩
  obtain ⟨hl,hu,hz⟩ := near hn hy
  have hh := small_den hn hy
  have hr : 7/5*kernelN s y ≤ 37/25*y*s := by
    linarith only [hh.2,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hl hs.1.1.le,sq_nonneg s]
  have he : 2*err d t y ≤ 7/2*(77/100)*d^2 := by
    linarith only [(error_bounds hd ht (box hy)).2 hz,sq_nonneg d]
  have hδ := scaled hd ht hs hy (by norm_num) hh.1 hr he
  have hw := weight_box hm hy
  have hw' : 993/1000 ≤ weight m y := by linarith [hw.2.2,hu,hs']
  have hp := hs.1.1
  have h0 := hd.1
  rw [mul_div_assoc,mul_div_assoc]
  rw [mul_div_assoc,mul_div_assoc] at hδ
  linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ weight m y from (Real.exp_pos _).le),
    mul_le_mul_of_nonneg_right hw' (div_pos h0 hp).le,
    mul_le_mul_of_nonneg_right hw.2.1 (show 0 ≤ d^2/s^2 by positivity),
    (div_pos h0 hp).le]

end
end VortexM2.Tip
