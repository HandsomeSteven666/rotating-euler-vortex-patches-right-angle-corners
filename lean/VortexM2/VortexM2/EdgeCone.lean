import VortexM2.EdgeRise

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def endY : ℝ := 37/5000

theorem cut_range (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    79/100*y ≤ cutHeight G y ∧ cutHeight G y ≤ 34/25*y := by
  let S := insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  have hp := hy.1
  have hu : y ≤ 37/5000 := hy.2
  have hh : 50/37*y ∈ S := by
    refine mem_insert_of_mem _ ⟨⟨by positivity,by linarith [Real.pi_gt_three]⟩,?_⟩
    refine le_trans ?_ (hg.1.1 _)
    unfold Cell.bot
    linarith only [(Wall.local_cone (Wall.bounds m) (d := 50/37*y)
      ⟨by positivity,by linarith⟩).1]
  have hl : 79/100*y ∈ lowerBounds S := by
    rintro s (rfl|hs)
    · linarith [Real.pi_gt_three]
    rcases le_or_gt s (1/100) with h|h
    · have h1 : y ≤ Wall.U (Wall.config m) s := hs.2.trans (hg.1.2 _)
      linarith only [hp,h1,(Wall.local_cone (Wall.bounds m) ⟨hs.1.1,h⟩).2]
    linarith
  exact ⟨le_csInf ⟨_,hh⟩ hl,(csInf_le ⟨_,hl⟩ hh).trans (by linarith)⟩

theorem sin_short (hz : z ∈ Icc 0 (1/50)) : 999/1000*z ≤ Real.sin z := by
  have h := pow_le_pow_left₀ hz.1 hz.2 2
  linarith only [sin_cubic_lower hz.1,mul_le_mul_of_nonneg_left h hz.1,hz.1]

theorem principal (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    947/1000 ≤ y*curvature (cutHeight G y) y := by
  let r := cutHeight G y
  have hl : 79/100*y ≤ r := (cut_range hg hy).1
  have hu : r ≤ 34/25*y := (cut_range hg hy).2
  have hp := hy.1
  have he : y ≤ 37/5000 := hy.2
  have hs := sin_short (z := r) ⟨by linarith,by linarith⟩
  have hN : kernelN r y ≤ 501/1000*(r^2+y^2) := by
    unfold kernelN
    linarith only [Tip.cosh_small (z := y) ⟨hp.le,by linarith⟩,one_sub_cos_le_quad r,sq_nonneg r]
  rw [curvature,← mul_div_assoc,le_div_iff₀ (kernelN_angle_pos hp.ne' _)]
  change 947/1000*kernelN r y ≤ y*Real.sin r
  linarith only [hN,mul_le_mul_of_nonneg_left hs hp.le,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hu hp.le,
    sq_nonneg y]

theorem dense (hm : 5 ≤ m) (hy : y ∈ Ioc 0 endY) : 997/1000 ≤ weight m y := by
  have he : y ≤ 37/5000 := hy.2
  unfold weight
  linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*y),he,
    mul_le_mul_of_nonneg_right (Tip.rate hm) hy.1.le]

theorem price (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    94/100*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y := by
  rw [← div_eq_mul_inv,div_le_iff₀ hy.1]
  linarith only [mul_le_mul (dense hm hy) (principal hg hy) (by norm_num) (wpos m y).le]

end
end VortexM2.Edge
