import VortexM2.WedgeKernel

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def gainA (r v d : ℝ) := F r 0 v - F r d v
def jump (r v x : ℝ) := Real.log (kernelN (r+x) v) - Real.log (kernelN (r-x) v)

theorem zero_gain (r v : ℝ) : gainA r v 0 = 0 := sub_self _

theorem dg (r : ℝ) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (gainA r v) (jump r v x) x := by
  let t := v+1
  let y : ℝ := 1
  have hy : 0 < y := one_pos
  have hne : t ≠ y := by unfold t y; linarith
  let f (s : ℝ) := Real.log (kernelN s (t-y))
  let J (x : ℝ) := ∫ s in (0:ℝ)..x, f s
  let A (s : ℝ) := 2*t+2*Real.log (kernelN s y)
  have hA : Continuous A := continuous_const.add
    (continuous_const.mul (log_kernelN_continuous hy.ne'))
  have hf : Continuous f := log_kernelN_continuous (sub_ne_zero.mpr hne)
  have hj (x : ℝ) : HasDerivAt J (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hj' (a b : ℝ) : (∫ s in a..b, f s) = J b - J a := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a b)
    unfold J
    linarith
  have he : tail r t y = fun d =>
      (∫ s in r..Real.pi, A s) - (J (Real.pi-d)-J (r-d)) - (J (Real.pi+d)-J (r+d)) := by
    funext d
    have hm : Continuous (fun s => f (s-d)) := hf.comp (continuous_id.sub continuous_const)
    have hp : Continuous (fun s => f (s+d)) := hf.comp (continuous_id.add continuous_const)
    change (∫ s in r..Real.pi, A s - f (s-d) - f (s+d)) = _
    rw [intervalIntegral.integral_sub ((hA.sub hm).intervalIntegrable _ _) (hp.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,hj',hj']
  have hd (x : ℝ) : HasDerivAt (tail r t y) (f (r+x) - f (r-x)) x := by
    have hsub (c : ℝ) := (hj (c-x)).comp x ((hasDerivAt_id' x).const_sub c)
    have hadd (c : ℝ) := (hj (c+x)).comp x ((hasDerivAt_id' x).const_add c)
    have hx : f (Real.pi+x) = f (Real.pi-x) := by
      simp only [f,kernelN,add_comm Real.pi x,Real.cos_add_pi,Real.cos_pi_sub]
    rw [he]
    convert (((hsub Real.pi).sub (hsub r)).const_sub
      (∫ s in r..Real.pi, A s)).sub ((hadd Real.pi).sub (hadd r)) using 1
    rw [hx]
    ring
  have he' : gainA r v = fun z => tail r t y z - tail r t y 0 := by
    funext z
    rw [tail_eq r z hy hne,tail_eq r 0 hy hne,show t-y = v by unfold t y; ring,gainA]
    ring
  rw [he']
  have h := (hd x).sub_const (tail r t y 0)
  unfold f at h
  rw [show t-y=v by unfold t y; ring] at h
  exact h

theorem sandwich (r x : ℝ) (hv : 0 < v) :
    2*Real.sin r*Real.sin x/kernelN (r+x) v ≤ jump r v x ∧
    jump r v x ≤ 2*Real.sin r*Real.sin x/kernelN (r-x) v := by
  have ha := kernelN_angle_pos hv.ne' (r+x)
  have hb := kernelN_angle_pos hv.ne' (r-x)
  have he : kernelN (r+x) v-kernelN (r-x) v=2*Real.sin r*Real.sin x := by
    rw [kernelN,kernelN,Real.cos_add,Real.cos_sub]; ring
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  rw [Real.log_div hb.ne' ha.ne'] at h2
  rw [← he,jump,sub_div,sub_div,div_self ha.ne',div_self hb.ne']
  constructor <;> linarith

theorem gain_mono (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) :
    MonotoneOn (gainA r v) (Icc 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (dg r hv x).continuousAt.continuousWithinAt)
    (fun x _ => (dg r hv x).hasDerivWithinAt)
  intro x hx
  have h : x ∈ Icc 0 Real.pi := interior_subset hx
  exact le_trans (div_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2))
    (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)) (kernelN_angle_pos hv.ne' _).le)
    (sandwich _ _ hv).1

theorem up_gain (r : ℝ) (hv : 0 < v) (hd : 0 ≤ d) (k : ℝ)
    (hu : ∀ x ∈ Icc 0 d, jump r v x ≤ k) : gainA r v d ≤ k*d := by
  have h := (convex_Icc 0 d).image_sub_le_mul_sub_of_deriv_le
    (f := gainA r v) (C := k)
    (fun x _ => (dg r hv x).continuousAt.continuousWithinAt)
    (fun x _ => (dg r hv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(dg r hv x).deriv]; exact hu x (interior_subset hx))
    0 (left_mem_Icc.mpr hd) d (right_mem_Icc.mpr hd) hd
  simpa only [zero_gain,sub_zero] using h

theorem low_gain (r : ℝ) (hv : 0 < v) (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ∃ u ≤ jump r v x, HasDerivAt f u x) :
    f b - f a ≤ gainA r v b - gainA r v a := by
  have h0 : MonotoneOn (fun x => gainA r v x - f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      obtain ⟨_,_,hu⟩ := h x hx
      exact ((dg r hv x).sub hu).continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,_,hu⟩ := h x (interior_subset hx)
      exact ((dg r hv x).sub hu).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_,hl,hu⟩ := h x (interior_subset hx)
    rw [((dg r hv x).sub hu).deriv]
    exact sub_nonneg.mpr hl
  have hh : gainA r v a-f a ≤ gainA r v b-f b :=
    h0 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith
#print axioms low_gain

end
end VortexM2.Wedge
