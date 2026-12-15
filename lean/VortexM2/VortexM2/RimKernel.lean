import VortexM2.RimNumbers

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

def Edge (d : ℝ) := Real.pi - 1/10 ≤ d ∧ d ≤ Real.pi

def Q (a b y s : ℝ) := 2/3 + logs a (low-y) s + logs b (high-y) s -
    Real.log (kernelN s y) - Real.log (Real.cosh (roof-y) + Real.cos s)

def RegularY (y : ℝ) := 0 < y ∧ y < roof ∧ low ≠ y ∧ high ≠ y

theorem cos_edge (hd : Edge d) : Real.cos d ≤ -(99/100) := by
  have h := one_sub_cos_le_quad (Real.pi-d)
  rw [Real.cos_pi_sub] at h
  nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hd.2)
    (show Real.pi-d ≤ 1/10 by linarith [hd.1]) 2]

theorem paired (hv : v ≠ 0) (hb : 0 < x)
    (h : Real.cosh v - Real.cos s * Real.cos d ≤ x) :
    logs d v s ≤ Real.log x := by
  have ha := kernelN_angle_pos hv (s-d)
  have hc := kernelN_angle_pos hv (s+d)
  have hu : kernelN (s-d) v + kernelN (s+d) v ≤ 2*x := by
    rw [kernelN,kernelN,Real.cos_add,Real.cos_sub]
    linarith only [h]
  apply le_of_mul_le_mul_right _ hb
  rw [Five.logs]
  linarith only [Arch.log_line ha hb,Arch.log_line hc hb,hu]

theorem paired_edge (hd : Edge d) (hs : Edge s) (hv : v ≠ 0) :
    logs d v s ≤ Real.log (Real.cosh v - 49/50) := by
  apply paired hv (by linarith [Real.one_le_cosh v])
  nlinarith [cos_edge hd,cos_edge hs,
    mul_nonneg (sub_nonneg.mpr (cos_edge hd)) (sub_nonneg.mpr (cos_edge hs))]

theorem ct (a b : ℝ) (hy : RegularY y) : Continuous (Q a b y) := by
  have h := log_kernelN_continuous (sub_ne_zero.mpr hy.2.1.ne')
  have hh : Continuous (fun s => Real.log (Real.cosh (roof-y)+Real.cos s)) := by
    simpa only [Function.comp_def,kernelN,Real.cos_add_pi,sub_neg_eq_add] using
      (h.comp (continuous_id'.add (continuous_const (y := Real.pi))))
  exact (((continuous_const.add (Five.logs_cont _ (sub_ne_zero.mpr hy.2.2.1))).add
    (Five.logs_cont _ (sub_ne_zero.mpr hy.2.2.2))).sub (log_kernelN_continuous hy.1.ne')).sub hh

end
end VortexM2.Rim
