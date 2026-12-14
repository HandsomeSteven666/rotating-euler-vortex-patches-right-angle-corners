import VortexM2.EdgeCone

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem wide_cut (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/5)) :
    7/10*y ≤ cutHeight G y ∧ cutHeight G y ≤ 2*y := by
  let S := insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  have hp := hy.1
  have hu := hy.2
  have hh : 2*y ∈ S := by
    have hx : 2*y ∈ Ioc 0 Real.pi := ⟨by positivity,by linarith [Real.pi_gt_three]⟩
    have hf : Tip.InWall m (2*y) (G (2*y)) := ⟨hg.1.1 _,hg.1.2 _⟩
    refine mem_insert_of_mem _ ⟨hx,?_⟩
    rcases le_or_gt (2*y) (1/100) with h|h
    · linarith only [hp,(Tip.near ⟨hx.1,h⟩ hf).1]
    linarith only [(Tip.middle ⟨h,by linarith⟩ hf).1]
  have hl : 7/10*y ∈ lowerBounds S := by
    rintro s (rfl|hs)
    · linarith [Real.pi_gt_three]
    have h1 := hs.2.trans (((Cell.walls m).cap hg s hs.1).2.2)
    linarith
  exact ⟨le_csInf ⟨_,hh⟩ hl,csInf_le ⟨_,hl⟩ hh⟩

theorem wide_price (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/5)) :
    68/100*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y := by
  let r := cutHeight G y
  have hl : 7/10*y ≤ r := (wide_cut hg hy).1
  have hu : r ≤ 2*y := (wide_cut hg hy).2
  have hp := hy.1
  have he := hy.2
  have hr : 0 ≤ r := by linarith
  have hs : 97/100*r ≤ Real.sin r := by
    have h : r ≤ 2/5 := by linarith
    linarith only [sin_cubic_lower hr,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr h 2) hr,hr]
  have hN : kernelN r y ≤ 1/2*r^2+55/100*y^2 := by
    unfold kernelN
    linarith only [Tip.cosh_medium (z := y) ⟨hp.le,by linarith⟩,one_sub_cos_le_quad r]
  have hc : 3/4 ≤ y*curvature (cutHeight G y) y := by
    rw [curvature,← mul_div_assoc,le_div_iff₀ (kernelN_angle_pos hp.ne' _)]
    change 3/4*kernelN r y ≤ y*Real.sin r
    linarith only [hN,mul_le_mul_of_nonneg_left hs hp.le,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hu hp.le,
      sq_nonneg y]
  have hw : 92/100 ≤ weight m y := by
    unfold weight
    linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*y),he,
      mul_le_mul_of_nonneg_right (Tip.rate hm) hp.le]
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [mul_le_mul hw hc (by norm_num) (wpos m y).le]

theorem wide_log : 13/4 ≤ Real.log ((1/5)/endY) := by
  have h : Real.exp (1/4) ≤ 13/10 := by
    have h' := Real.exp_bound' (x := (1/4:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  apply (Real.le_log_iff_exp_le (by norm_num [endY])).mpr
  rw [show (13/4:ℝ) = (3:ℕ)*1+1/4 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 3) h
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num [endY])

end
end VortexM2.Edge
