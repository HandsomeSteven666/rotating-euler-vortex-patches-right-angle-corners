import VortexM2.TipRatio

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem collar (hm : 5 ≤ m) (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hs' : s ∈ Ioc (1/100) (2/5)) (hy : InWall m s y) :
    3/4*d/s ≤ weight m y * delta d t s y := by
  obtain ⟨hl,hu,hz⟩ := middle hs' hy
  have hp := hs.1.1
  have h0 := hd.1
  have hh : 1/8*s^2 ≤ kernelN s y := by
    linarith only [Wedge.angular (show |s| ≤ Real.pi by rw [abs_of_pos hp]; exact hs.1.2) y]
  have hr : 53/50*kernelN s y ≤ 37/25*y*s := by
    unfold kernelN
    linarith only [cosh_medium ⟨(box hy).1,hz⟩,one_sub_cos_le_quad s,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hl hp.le,sq_nonneg s]
  have he : 2*err d t y ≤ 144*(1/8)*d^2 := by
    linarith only [(error_bounds hd ht (box hy)).1]
  have hδ := scaled hd ht hs hy (by norm_num) hh hr he
  have hx : d/s ≤ 1/10000 := (div_le_iff₀ hp).mpr (by linarith [tiny hd,hs'.1])
  rw [mul_div_assoc,mul_div_assoc,← div_pow] at hδ
  have hδ' : d/s ≤ delta d t s y := by
    linarith only [hδ,mul_le_mul_of_nonneg_right hx (div_pos h0 hp).le,(div_pos h0 hp).le]
  have hw : 3/4 ≤ weight m y := by linarith only [(weight_box hm hy).2.2,hz]
  rw [mul_div_assoc]
  exact mul_le_mul hw hδ' (div_pos h0 hp).le (Real.exp_pos _).le

theorem remote (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hs' : 2/5 < s) (hy : InWall m s y) :
    0 ≤ weight m y * delta d t s y := by
  have hv : 1/10 ≤ y := by
    have hl : s/4 ≤ y := (Wall.cone_low (Wall.bounds m) hs.1).trans hy.1
    linarith
  have he : err d t y ≤ y*t := by
    linarith only [(error_bounds hd ht (box hy)).1,
      mul_le_mul_of_nonneg_right (tiny hd) hd.1.le,
      mul_le_mul hv ht.1 (by linarith [hd.1]) (box hy).1,hd.1]
  refine mul_nonneg (Real.exp_pos _).le ?_
  apply le_of_mul_le_mul_left _ (translated (y := y) (t := t) hd hs).1
  linarith only [step hd ht hs (box hy).1,he]

end
end VortexM2.Tip
