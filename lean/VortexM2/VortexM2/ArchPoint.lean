import VortexM2.ArchInterpolate

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

abbrev source (d t : ℝ) := Source.test 8 d t (height 8 t)
abbrev peak := source Real.pi roof
abbrev half (t : ℝ) := source mid t

theorem cap_one (s : ℝ) (hy : y < roof) :
    Real.log (kernelN 0 (roof-y)) ≤ Real.log (Real.cosh (roof-y)+Real.cos s) := by
  apply Real.log_le_log (Nzero hy)
  rw [kernelN,Real.cos_zero]
  linarith only [Real.neg_one_le_cos s]

theorem mass_gap (s : ℝ) (ht : t ∈ Ioc 0 1) (hy : 0 < y) :
    (factor-t)*kernelU Real.pi y ≤ (factor-height 8 t)*kernelU s y := by
  have hb : height 8 t ≤ t := by
    rw [height,weight,neg_mul]
    exact sub_nonneg.mp (hb_linear_gap_bounds (Vertical.rate_pos (by decide : 1 ≤ 8)) ht.1).1
  have hp : 0 ≤ factor-height 8 t := by linarith [ht.2,height_bounds.1]
  exact mul_le_mul (sub_le_sub_left hb _) (U_min _ hy) (Ul _ hy.le) hp

theorem compare_W (ht : t ∈ Ioc 0 1) (hs : Regular mid s) (hy : y ∈ Ioo 0 roof) :
    kernelW Real.pi roof s y - 2*factor*kernelU s y -
      (kernelW mid t s y - 2*height 8 t*kernelU s y) ≤
    2*(main y-mix t (ded0 (Real.exp (-y))) (ded1 (Real.exp (-y)))) := by
  have hh := save ⟨ht.1.le,ht.2⟩ hy.1.le
  unfold saving at hh
  rw [Band.top_eq,main,B]
  change _ - (2*t + 2*Real.log (kernelN s y) - Real.log (kernelN (s-mid) (t-y)) -
    Real.log (kernelN (s+mid) (t-y)) - 2*height 8 t*kernelU s y) ≤ _
  unfold kernelN at hh
  have h := two_logs hs (t-y)
  have hj := cap_one s hy.2
  unfold kernelN at h hj ⊢
  linarith only [hh,h,mass_gap s ht hy.1,hj]

theorem point (ht : t ∈ Ioc 0 1) (hs : Regular mid s) (hy : y ∈ Ioo 0 roof) :
    peak (s,y) - half t (s,y) ≤ 2*claim t y := by
  have h := mul_le_mul_of_nonneg_left (compare_W ht hs hy) (Vertical.wpos 8 y).le
  unfold peak half source Source.test W V claim baseline Barrier.P discounted mix
  unfold main mix at h
  dsimp only
  unfold factor at h
  linarith only [h]

end
end VortexM2.Arch
