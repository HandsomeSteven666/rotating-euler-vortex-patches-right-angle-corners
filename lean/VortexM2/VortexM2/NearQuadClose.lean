import VortexM2.NearQuadRegion

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem Region.delta (h : Region c U) : ‖U-1‖ ≤ 13/8*|c-1| := by
  have he := norm_add_le (U-c) ((c:ℂ)-1)
  rw [sub_add_sub_cancel,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.ofReal_one] at he
  linarith only [he,h.side]

theorem Region.mid_near (h : Region c U) : Near c U := by
  rw [Near,abs_of_pos h.pos]
  linarith only [h.mid,h.pos]

theorem Region.left_near (h : Region c U) : Near (c-1) (U-1) := by
  rw [Near,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_sub_cancel_right]
  linarith only [h.side,abs_nonneg (c-1)]

theorem Region.right_near (h : Region c U) : Near (c+1) (U+1) := by
  rw [Near,Complex.ofReal_add,Complex.ofReal_one,add_sub_add_right_eq_sub,
    abs_of_pos (add_pos h.pos zero_lt_one)]
  linarith only [h.mid,h.pos]

theorem Region.upper (h : Region c U) (hq : ‖Q-1‖ ≤ 1/40) : Near c (U*Q) := by
  rw [Near,abs_of_pos h.pos,show U*Q-c = U-c+U*(Q-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith only [h.mid,h.pos,mul_le_mul h.size hq (norm_nonneg _)
    (mul_nonneg (by norm_num) h.pos.le)]

theorem Region.jump (h : Region c U) (hp : ‖P-1‖ ≤ 1/40)
    (hd : ‖Q-P‖ ≤ 1/3584*‖Complex.log U‖) : Near (c-1) (U*Q-P) := by
  have ha : ‖U‖ * ‖Q-P‖ ≤ 1/256 * ‖U-1‖ := by
    linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg U),h.log_product]
  rw [Near,Complex.ofReal_sub,Complex.ofReal_one,show U*Q-P-(c-1) =
    (U-c)+(U-1)*(P-1)+U*(Q-P) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul]
  linarith only [ha,h.side,h.delta,mul_le_mul_of_nonneg_left hp (norm_nonneg (U-1)),
    abs_nonneg (c-1)]

end
end VortexM2.NearQuad
