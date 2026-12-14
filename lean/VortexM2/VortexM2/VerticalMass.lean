import VortexM2.PoissonTail
import VortexM2.BandRegular
import VortexM2.TopPotential

/-! Angular section functions for the vertical test. The proof follows
the two half-sector comparisons of Huang–Tong–Zheng §5. We work with
the completed graph and retain the actual flux at a scalar zero. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Vertical
open Reflected Band Sector
noncomputable section

def logs (d v s : ℝ) := Real.log (kernelN (s-d) v) + Real.log (kernelN (s+d) v)
def pair (d v s : ℝ) := mass v (s-d) + mass v (s+d)
def F (r d v : ℝ) := ∫ s in r..Real.pi, logs d v s
def J (r d v : ℝ) := ∫ s in r..Real.pi, pair d v s
def width (r : ℝ) := 2*(Real.pi-r)

variable {r d v x t y : ℝ}

theorem lc (d : ℝ) (hv : v ≠ 0) : Continuous (logs d v) :=
  ((log_kernelN_continuous hv).comp (continuous_id.sub continuous_const)).add
    ((log_kernelN_continuous hv).comp (continuous_id.add continuous_const))

theorem pc (d : ℝ) (hv : v ≠ 0) : Continuous (pair d v) := by
  have h : Continuous (mass v) := continuous_const.div
    (continuous_const.sub Real.continuous_cos) (fun s => (kernelN_angle_pos hv s).ne')
  exact (h.comp (continuous_id.sub continuous_const)).add (h.comp (continuous_id.add continuous_const))

theorem pair_nn (d s : ℝ) (hv : 0 < v) : 0 ≤ pair d v s := by
  have h (x : ℝ) : 0 ≤ mass v x :=
    div_nonneg (Real.sinh_nonneg_iff.mpr hv.le) (kernelN_angle_pos hv.ne' x).le
  exact add_nonneg (h _) (h _)

theorem full (d : ℝ) (hv : 0 < v) : J 0 d v = 2*Real.pi := by
  let f := mass v
  have hc := mass_cont hv
  have he : (∫ s in (-d)..(Real.pi-d), f s) = ∫ s in (d-Real.pi)..d, f s := by
    have h : (fun s => f s) = fun s => f (0-s) := by
      funext s
      simp [f,mass,kernelN]
    conv => lhs; rw [h,intervalIntegral.integral_comp_sub_left]
    simp
  have hf : (∫ s in (d-Real.pi)..0, f s) = ∫ s in (0:ℝ)..(Real.pi-d), f s := by
    have h : (fun s => f s) = fun s => f (0-s) := by
      funext s
      simp [f,mass,kernelN]
    conv => lhs; rw [h,intervalIntegral.integral_comp_sub_left]
    simp
  have hp : (∫ s in Real.pi..(Real.pi+d), f s) = ∫ s in (Real.pi-d)..Real.pi, f s := by
    have h : (fun s => f s) = fun s => f (2*Real.pi-s) := by
      funext s
      simp [f,mass,kernelN,Real.cos_two_pi_sub]
    conv => lhs; rw [h,intervalIntegral.integral_comp_sub_left]
    rw [show 2*Real.pi-(Real.pi+d) = Real.pi-d by ring,show 2*Real.pi-Real.pi = Real.pi by ring]
  have step (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable b c)
  have h0 : (∫ s in (0:ℝ)..Real.pi, f s) = Real.pi := poisson_half_mean hv
  change (∫ s in (0:ℝ)..Real.pi, f (s-d)+f (s+d)) = _
  have h1 : Continuous (fun s => f (s-d)) := hc.comp (continuous_id.sub continuous_const)
  have h2 : Continuous (fun s => f (s+d)) := hc.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,zero_sub,zero_add,
    he,← step (d-Real.pi) 0 d,hf,← step d Real.pi _,hp]
  change (∫ s in (0:ℝ)..(Real.pi-d), f s) + _ + _ = _
  unfold f at h0 ⊢
  linarith only [h0,step 0 d Real.pi,step 0 (Real.pi-d) Real.pi]

theorem above_half (hr : r ∈ Icc 0 d) (hd : d ≤ Real.pi/2) (hv : 0 < v) :
    Real.pi ≤ J r d v := by
  have hd0 := hr.1.trans hr.2
  have hdπ : d ≤ Real.pi := by linarith [Real.pi_pos]
  let f := mass v
  have hc : Continuous f := mass_cont hv
  have hnn (s : ℝ) : 0 ≤ f s :=
    div_nonneg (Real.sinh_nonneg_iff.mpr hv.le) (kernelN_angle_pos hv.ne' _).le
  have step (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable b c)
  have hp : (∫ s in Real.pi..(Real.pi+d), f s) = ∫ s in (Real.pi-d)..Real.pi, f s := by
    have h : (fun s => f s) = fun s => f (2*Real.pi-s) := by
      funext s
      simp [f,mass,kernelN,Real.cos_two_pi_sub]
    conv => lhs; rw [h,intervalIntegral.integral_comp_sub_left]
    rw [show 2*Real.pi-(Real.pi+d) = Real.pi-d by ring,show 2*Real.pi-Real.pi = Real.pi by ring]
  have h0 : (∫ s in (0:ℝ)..Real.pi, f s) = Real.pi := poisson_half_mean hv
  change _ ≤ ∫ s in r..Real.pi, f (s-d)+f (s+d)
  have h1 : Continuous (fun s => f (s-d)) := hc.comp (continuous_id.sub continuous_const)
  have h2 : Continuous (fun s => f (s+d)) := hc.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,
    ← step (r-d) 0 _,← step (r+d) Real.pi _,hp]
  have ha : 0 ≤ ∫ s in (r-d)..0, f s := intervalIntegral.integral_nonneg
    (sub_nonpos.mpr hr.2) (fun s _ => hnn s)
  have hb : 0 ≤ ∫ s in (r+d)..Real.pi, f s := intervalIntegral.integral_nonneg
    (by linarith [hr.2]) (fun s _ => hnn s)
  linarith only [ha,hb,h0,step 0 (Real.pi-d) Real.pi]

theorem pair_odd (d v s : ℝ) : pair d (-v) s = -pair d v s := by
  simp only [pair,mass,kernelN,Real.sinh_neg,Real.cosh_neg]
  ring

theorem logs_even (d v s : ℝ) : logs d (-v) s = logs d v s := by
  simp only [logs,kernelN,Real.cosh_neg]

theorem W_eq (d t y s : ℝ) : kernelW d t s y = 2*t+logs 0 y s-logs d (t-y) s := by
  simp only [kernelW,logs,kernelN,kernelDminus,kernelDplus,sub_zero,add_zero]
  ring

theorem tail_eq (r d : ℝ) (hy : 0 < y) (ht : t ≠ y) :
    tail r t y d = width r*t + F r 0 y - F r d (t-y) := by
  have hc := lc 0 hy.ne'
  unfold tail F width
  simp_rw [W_eq]
  rw [intervalIntegral.integral_sub ((continuous_const.add hc).intervalIntegrable _ _)
    ((lc d (sub_ne_zero.mpr ht)).intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem maximum (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi) (hv : 0 < v) :
    F r d v ≤ F r 0 v := by
  have h := (tail_mono hr hv hv.ne).2 (left_mem_Icc.mpr Real.pi_pos.le) hd hd.1
  rw [tail_eq r _ hv hv.ne,tail_eq r _ hv hv.ne,zero_sub] at h
  have he (x : ℝ) : F r x (-v) = F r x v := by unfold F; simp_rw [logs_even]
  rw [he,he] at h
  linarith

#print axioms above_half
end
end VortexM2.Vertical
