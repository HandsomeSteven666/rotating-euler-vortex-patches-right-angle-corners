import VortexM2.CeilingDerivative

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def vert (t s : ℝ) :=
  2*weight 2 (old s)*(t+Real.log (kernelN s (old s))-Real.log (kernelN s (t-old s)))

def lid (t s : ℝ) :=
  (Ioc 0 (t/4)).indicator (fun u => 2*t*Real.exp (-u)) s +
  (Ioc (t/4) Real.pi).indicator (fun u => 2*t*u⁻¹) s -
  (Ioc (4/5) Real.pi).indicator (fun u => 4/5*t*u⁻¹) s

theorem vert_long (hs : s ∈ Ioc 0 Real.pi) (ht : 0 ≤ t)
    (he : weight 2 (old s)*massPrice s ≤ a) : vert t s ≤ 2*t*a*s⁻¹ := by
  rw [vert,← div_eq_mul_inv,le_div_iff₀ hs.1]
  linarith only [mul_le_mul_of_nonneg_left (vertical_step hs ht (old s))
    (Vertical.wpos 2 (old s)).le,mul_le_mul_of_nonneg_left he ht]

theorem vert_short (hs : s ∈ Ioc 0 (4/5)) (hx : s ≤ t/4) :
    vert t s ≤ 2*t*Real.exp (-s) := by
  have h : s ∈ Ioc 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  have hu := (Corner.size h).2.1
  have ht : 0 ≤ t := by linarith [hs.1]
  have hj : Real.log (kernelN s (old s)) ≤ Real.log (kernelN s (t-old s)) := by
    apply Real.log_le_log (rate_den h _)
    apply sub_le_sub_right
    rw [Real.cosh_le_cosh,abs_of_nonneg (Corner.size h).1]
    exact le_trans (by linarith) (le_abs_self _)
  have he : weight 2 (old s) ≤ Real.exp (-s) := by
    rw [weight_two]
    exact Real.exp_le_exp.mpr (neg_le_neg (short hs))
  unfold vert
  linarith only [mul_le_mul_of_nonneg_left hj (Vertical.wpos 2 (old s)).le,
    mul_le_mul_of_nonneg_left he ht]

theorem vert_lid (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 (16/5)) :
    vert t s ≤ lid t s := by
  have hb : t/4 ≤ 4/5 := by linarith [ht.2]
  unfold lid
  rcases le_or_gt s (t/4) with h|h
  · rw [indicator_of_mem (show s ∈ Ioc 0 (t/4) from ⟨hs.1,h⟩),
      indicator_of_not_mem (show s ∉ Ioc (t/4) Real.pi from fun e => e.1.not_le h),
      indicator_of_not_mem (show s ∉ Ioc (4/5) Real.pi from fun e => e.1.not_le (h.trans hb)),
      add_zero,sub_zero]
    exact vert_short ⟨hs.1,h.trans hb⟩ h
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (t/4) from fun e => h.not_le e.2),
    indicator_of_mem (show s ∈ Ioc (t/4) Real.pi from ⟨h,hs.2⟩),zero_add]
  rcases le_or_gt s (4/5) with l|l
  · rw [indicator_of_not_mem (show s ∉ Ioc (4/5) Real.pi from fun e => e.1.not_le l),sub_zero]
    simpa only [mul_one] using vert_long hs ht.1.le (weight_all hs)
  rw [indicator_of_mem (show s ∈ Ioc (4/5) Real.pi from ⟨l,hs.2⟩)]
  linarith only [vert_long hs ht.1.le (weight_long hs l.le)]

end
end VortexM2.Ceiling
