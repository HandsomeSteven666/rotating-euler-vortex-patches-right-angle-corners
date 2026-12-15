import VortexM2.ArchSurface
import VortexM2.SharpCost

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

def credit (y : ℝ) :=
  if y ≤ edge then max 0 (discounted ded2 y) else 8/25*tail (roof-y)

theorem tail_int :
    IntervalIntegrable (fun y => 8/25*tail (roof-y)) volume edge roof ∧
    (∫ y in edge..roof, 8/25*tail (roof-y)) = 64/75 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 1))
  have hi : IntervalIntegrable (fun y => Real.log (roof-y)) volume edge roof := by
    simpa only [sub_zero,show roof-1 = edge by norm_num [roof,edge]] using
      (h.comp_sub_left roof).symm
  have j : IntervalIntegrable (fun _ => (2:ℝ)/3) volume edge roof :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(j.sub (hi.const_mul 2)).const_mul _,?_⟩
  unfold tail
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub j (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_comp_sub_left,sub_self,show roof-edge = 1 by norm_num [roof,edge],
    integral_log]
  norm_num

theorem before_edge (hx : x ∈ Icc 0 edge) :
    IntervalIntegrable credit volume 0 x ∧
    (∫ y in (0:ℝ)..x, discounted ded2 y) ≤ ∫ y in (0:ℝ)..x, credit y := by
  have hc : Continuous (fun y => max 0 (discounted ded2 y)) := by
    apply continuous_const.max
    unfold discounted
    apply (weight_cont 8).mul
    unfold ded2
    fun_prop
  obtain ⟨i,h⟩ := Sharp.replace hx.1 (hc.intervalIntegrable _ _) (g := credit)
    (fun _ hy => if_pos (hy.2.trans hx.2))
  refine ⟨i,?_⟩
  rw [h]
  exact intervalIntegral.integral_mono_on hx.1 (debit2 _).1
    (hc.intervalIntegrable _ _) (fun _ _ => le_max_right _ _)

theorem full_credit :
    IntervalIntegrable credit volume 0 roof ∧
    9/4 ≤ ∫ y in (0:ℝ)..roof, credit y := by
  obtain ⟨i,h⟩ := before_edge (right_mem_Icc.mpr (by norm_num [edge] : 0 ≤ edge))
  obtain ⟨j,k⟩ := Sharp.replace r_big.le tail_int.1 (g := credit)
    (fun _ hy => if_neg hy.1.not_le)
  refine ⟨i.trans j,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i j,k,tail_int.2]
  have hl : 7/5 ≤ ∫ y in (0:ℝ)..edge, discounted ded2 y := late
  linarith only [h,hl]

theorem pos_credit (hy : y ∈ Icc 0 roof) : 0 ≤ credit y := by
  unfold credit
  split
  · exact le_max_left _ _
  rename_i h
  have ha := Real.log_nonpos (sub_nonneg.mpr hy.2) (by unfold roof; unfold edge at h; linarith)
  unfold tail
  linarith

theorem after_edge (hy : y ∈ Ioo edge roof) :
    credit y ≤ weight 8 y*cutback (roof-y) ∧ credit y ≤ baseline y := by
  have hx : 0 ≤ tail (roof-y) := by
    have h := Real.log_nonpos (sub_nonneg.mpr hy.2.le)
      (show roof-y ≤ 1 by have hj : 7/2 < y := hy.1; unfold roof; linarith)
    unfold tail
    linarith
  have hw : 8/25 ≤ weight 8 y := by
    apply le_trans _ (Vertical.wanti (by decide : 1 ≤ 8) hy.2.le)
    rw [w8,show roof/4 = 9/8 by norm_num [roof]]
    linarith only [drop.1]
  have h : credit y ≤ weight 8 y*cutback (roof-y) := by
    rw [credit,if_neg hy.1.not_le]
    exact mul_le_mul hw (tail_le (sub_pos.mpr hy.2)) hx (Vertical.wpos 8 y).le
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_left (top_range hy).2 (Vertical.wpos 8 y).le)⟩

#print axioms full_credit

end
end VortexM2.Arch
