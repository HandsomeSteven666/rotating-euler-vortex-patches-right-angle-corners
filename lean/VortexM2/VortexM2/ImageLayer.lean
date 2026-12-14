import VortexM2.PoissonTail

/-! At angle zero the reflected quotient decreases by convexity. Moving
away from zero adds a nonnegative term that decreases with height. -/
open Set MeasureTheory
namespace VortexM2.Reflected
open Band
noncomputable section
variable {r x y t u : ℝ}

def gap (r v x : ℝ) := Real.log (kernelN (r+x) v) - Real.log (kernelN (r-x) v)

theorem tail_deriv (r x : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    HasDerivAt (tail r t y) (gap r (t-y) x) x := by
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
  exact hd x

theorem gap_mono (hr : r ∈ Icc 0 Real.pi) (hx : x ∈ Icc 0 Real.pi)
    (ht : 0 < t) (htu : t ≤ u) : gap r u x ≤ gap r t x := by
  have hu := ht.trans_le htu
  have hm := kernelN_angle_pos ht.ne' (r-x)
  have hp := kernelN_angle_pos ht.ne' (r+x)
  have hm' := kernelN_angle_pos hu.ne' (r-x)
  have hp' := kernelN_angle_pos hu.ne' (r+x)
  rw [gap,gap,← Real.log_div hp'.ne' hm'.ne',← Real.log_div hp.ne' hm.ne']
  apply Real.log_le_log (div_pos hp' hm')
  rw [div_le_div_iff₀ hm' hm]
  have he : Real.cos (r+x) ≤ Real.cos (r-x) := by
    rw [Real.cos_add,Real.cos_sub]
    linarith [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  have hc : Real.cosh t ≤ Real.cosh u :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos ht,abs_of_pos hu]; exact htu)
  unfold kernelN
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hc)]

theorem reflected_zero (r : ℝ) (hy : 0 < y) (ht : 0 < t) :
    tail r (-t) y 0 = (Real.pi-r)*(2*(-t)) - 2*(L r (t+y)-L r y) := by
  have h : (fun s => kernelW 0 (-t) s y) = fun s =>
      2*(-t) - 2*(Real.log (kernelN s (t+y))-Real.log (kernelN s y)) := by
    funext s
    simp only [kernelW,kernelDminus,kernelDplus,sub_zero,add_zero,kernelN,
      show -t-y = -(t+y) by ring,Real.cosh_neg]
    ring
  have h1 := log_kernelN_continuous (add_pos ht hy).ne'
  have h2 := log_kernelN_continuous hy.ne'
  unfold tail L
  rw [h,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul (h1.sub h2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]

theorem reflected (hr : r ∈ Icc 0 Real.pi) (hx : x ∈ Icc 0 Real.pi)
    (hy : 0 < y) (ht : 0 < t) (htu : t ≤ u) :
    tail r (-u) y x/u ≤ tail r (-t) y x/t := by
  have hu := ht.trans_le htu
  have hd (z : ℝ) (hz : 0 < z) (s : ℝ) : HasDerivAt (tail r (-z) y) (gap r (z+y) s) s := by
    have h := tail_deriv r s hy (show -z ≠ y by linarith)
    simpa only [gap,kernelN,show -z-y = -(z+y) by ring,Real.cosh_neg] using h
  have hm : AntitoneOn (fun s => tail r (-u) y s - tail r (-t) y s) (Icc 0 Real.pi) := by
    have hh (s : ℝ) := (hd u hu s).sub (hd t ht s)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (hh s).continuousAt.continuousWithinAt)
      (fun s _ => (hh s).hasDerivWithinAt)
    intro s hs
    exact sub_nonpos.mpr (gap_mono hr (interior_subset hs) (add_pos ht hy)
      (add_le_add htu le_rfl))
  have h0 : (0:ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
  have hg := (tail_mono hr hy (show -u ≠ y by linarith)).2 h0 hx hx.1
  have hb := hm h0 hx hx.1
  dsimp only at hb
  have hh : (tail r (-u) y x-tail r (-u) y 0)/u ≤
      (tail r (-t) y x-tail r (-t) y 0)/t := by
    have hn := sub_nonneg.mpr hg
    exact (div_le_div_of_nonneg_left hn ht htu).trans
      (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hzero : tail r (-u) y 0/u ≤ tail r (-t) y 0/t := by
    rw [reflected_zero r hy hu,reflected_zero r hy ht]
    have hs := secant hr hy ht htu
    rw [div_le_div_iff₀ ht hu] at hs
    rw [div_le_div_iff₀ hu ht]
    linarith
  rw [sub_div,sub_div] at hh
  linarith

#print axioms reflected
end
end VortexM2.Reflected
