import VortexM2.PlaneFitLast

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}

theorem moved_bound (h : Box p u q) (ha : side a) : |moved a p (u*q)| ≤ 2000*R := by
  unfold Primitive.moved
  exact (abs_sub _ _).trans ((add_le_add (anti_bound ha h.minus) (anti_bound ha h.neg)).trans_eq
    (by ring))

theorem plane_bound (h : Box p u q) : |plane p u q| ≤ 2^74 := by
  obtain ⟨h₁,h₂,h₃⟩ := three h.mem
  have ht : |p*tail q| ≤ 2*8 := by
    rw [abs_mul,abs_of_nonneg h.center.1]
    exact mul_le_mul h.center.2 (tail_le h.height) (abs_nonneg _) (by norm_num)
  have ha := mul_le_mul_of_nonneg_left (anti_bound h₁ h.prod) (by norm_num : (0:ℝ) ≤ 2)
  have hb := moved_bound h h₂
  have hc := moved_bound h h₃
  unfold Primitive.plane
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) ht) ?_)
  refine (add_le_add (add_le_add (abs_sub _ _) hc) le_rfl).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (add_le_add (add_le_add ha hb) le_rfl) le_rfl).trans (by norm_num [R])

theorem Pair.moved_close (h : Pair p u q x v y) (ha : side a) (hb : side b)
    (hd : |a-b| ≤ 1/2^320) :
    |moved a p (u*q) - moved b x (v*y)| ≤ 1/2^153 := by
  have hu : |(u*q-p)-(v*y-x)| ≤ 1/2^162 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h.prod h.center).trans (by norm_num))
  have hl : |-p - -x| ≤ 1/2^162 := by
    rw [neg_sub_neg,abs_sub_comm]
    exact h.center.trans (by norm_num)
  unfold Primitive.moved
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (anti_close ha hb h.src.minus h.dst.minus hd hu)
    (anti_close ha hb h.src.neg h.dst.neg hd hl)).trans (by norm_num))

theorem plane_close (h : Pair p u q x v y) : |plane p u q - plane x v y| ≤ 1/2^151 := by
  obtain ⟨h₁,h₂,h₃⟩ := three h.src.mem
  obtain ⟨g₁,g₂,g₃⟩ := three h.dst.mem
  have ha : |2*logAnti u (u*q) - 2*logAnti v (v*y)| ≤ 2*(1/2^154) := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left
      (anti_close h₁ g₁ h.src.prod h.dst.prod h.loc (h.prod.trans (by norm_num))) (by norm_num)
  have hb := h.moved_close h₂ g₂ (by rw [sub_sub_sub_cancel_right]; exact h.loc)
  have hc := h.moved_close h₃ g₃ (by rw [add_sub_add_right_eq_sub]; exact h.loc)
  have ht := h.last
  unfold Primitive.plane
  rw [sub_sub_sub_comm, sub_sub_sub_comm
    (2*logAnti u (u*q) - moved (u-1) p (u*q)), sub_sub_sub_comm (2*logAnti u (u*q))]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc)) ht).trans
      (by norm_num))

end
end VortexM2.PlaneFit
