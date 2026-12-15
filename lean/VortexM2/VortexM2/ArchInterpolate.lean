import VortexM2.ArchCut

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

theorem arc_convex (y : ℝ) : ConvexOn ℝ (Icc (0:ℝ) 1)
    (fun x => Real.log (Real.cosh (x-y))) := by
  have hd (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (x-y)))
      (Real.sinh (x-y)/Real.cosh (x-y)) x := by
    convert (((Real.hasDerivAt_cosh (x-y)).log (Real.cosh_pos _).ne').comp x
      ((hasDerivAt_id' x).sub_const y)) using 1
    rw [mul_one]
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro a _ b _ hab
  rw [(hd a).deriv,(hd b).deriv,div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have h := Real.sinh_nonneg_iff.mpr (show 0 ≤ b-y-(a-y) by linarith)
  rw [Real.sinh_sub] at h
  linarith only [h]

theorem save (ht : t ∈ Icc 0 1) (hy : 0 ≤ y) :
    mix t (ded0 (Real.exp (-y))) (ded1 (Real.exp (-y))) ≤ saving t y := by
  obtain ⟨a,b⟩ := credits hy
  apply (mix_le ht a b).trans
  have h := (arc_convex y).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  unfold mix saving
  linarith only [h]

theorem two_logs (hs : Regular mid s) (v : ℝ) :
    Real.log (kernelN (s-mid) v) + Real.log (kernelN (s+mid) v) ≤
      2*Real.log (Real.cosh v) := by
  obtain ⟨_,ha,hb⟩ := regular_cos_angles ⟨mid_mem.1.le,mid_mem.2⟩ hs.1 hs.2.1 hs.2.2
  have hl : 0 < kernelN (s-mid) v := sub_pos.mpr (ha.trans_le (Real.one_le_cosh _))
  have hr : 0 < kernelN (s+mid) v := sub_pos.mpr (hb.trans_le (Real.one_le_cosh _))
  rw [← Real.log_mul hl.ne' hr.ne',← show (↑(2:ℕ):ℝ) = 2 by norm_num,← Real.log_pow]
  apply Real.log_le_log (mul_pos hl hr)
  rw [kernelN,kernelN,mid,Real.cos_sub,Real.cos_add,Real.cos_pi_div_two]
  linarith only [sq_nonneg (Real.sin s*Real.sin (Real.pi/2))]

theorem U_min (s : ℝ) (hy : 0 < y) : kernelU Real.pi y ≤ kernelU s y := by
  have hn := kernelN_angle_pos hy.ne' s
  have hb : kernelN s y ≤ kernelN Real.pi y := by
    unfold kernelN; rw [Real.cos_pi]; exact sub_le_sub_left (Real.neg_one_le_cos _) _
  exact add_le_add_left
    (div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr hy.le) hn hb) _

end
end VortexM2.Arch
