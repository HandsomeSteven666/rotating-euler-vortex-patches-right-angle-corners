import VortexM2.EdgeFee

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem major_int (hd : 0 < d) (ht : 0 < t) :
    IntervalIntegrable (major d) volume 0 t ∧
    (∫ v in (0:ℝ)..t, major d v) ≤ 2*d^2 - d*t/5 + 3/5*t^2 := by
  have i : IntervalIntegrable (fun _ => Real.log d) volume 0 t := continuous_const.intervalIntegrable _ _
  have j := (i.sub intervalIntegral.intervalIntegrable_log').const_mul (2*d)
  have k : IntervalIntegrable (fun v : ℝ => 6/5*v) volume 0 t :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have l : IntervalIntegrable (fun _ => d/5) volume 0 t := continuous_const.intervalIntegrable _ _
  refine ⟨(j.add k).sub l,?_⟩
  unfold major
  rw [intervalIntegral.integral_sub (j.add k) l,intervalIntegral.integral_add j k,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i
      intervalIntegral.intervalIntegrable_log',integral_log,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (Tip.tangent hd ht) hd.le]

theorem first_int (hd : d ∈ Zone) (ht : largeT d t) :
    Integrable (clip t (fun y => first d (t-y))) (heightMeasure (8/5)) ∧
    (∫ y, clip t (fun z => first d (t-z)) y ∂heightMeasure (8/5)) ≤
      2*d^2-d*t/5-(177/100)*t^2 := by
  have h := bounds hd ht
  obtain ⟨i,hi⟩ := major_int hd.1 h.1
  have j : IntervalIntegrable (fun x : ℝ => 474/100*x) volume 0 t :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have k : IntervalIntegrable (first d) volume 0 t := i.sub j
  have l : IntervalIntegrable (fun y => first d (t-y)) volume 0 t := by
    simpa only [sub_zero,sub_self] using (k.comp_sub_left t).symm
  obtain ⟨ia,ha⟩ := crop le_rfl h.1.le (by linarith [h.2.2.2,hd.1]) l
  refine ⟨ia,?_⟩
  rw [clip,ha,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  unfold first
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const_mul (474/100),
    integral_id]
  linarith only [hi]

theorem second_int (hd : d ∈ Zone) (ht : largeT d t) :
    Integrable ((Ioc t (t+d)).indicator (fun y => second d (y-t))) (heightMeasure (8/5)) ∧
    (∫ y, (Ioc t (t+d)).indicator (fun z => second d (z-t)) y ∂heightMeasure (8/5)) ≤
      91/50*d^2 := by
  have h := bounds hd ht
  obtain ⟨i,hi⟩ := major_int hd.1 hd.1
  have j : IntervalIntegrable (fun _ => 29/50*d) volume 0 d := continuous_const.intervalIntegrable _ _
  have k : IntervalIntegrable (second d) volume 0 d := i.sub j
  have l : IntervalIntegrable (fun y => second d (y-t)) volume t (t+d) := by
    simpa only [zero_add,add_comm d t] using k.comp_sub_right t
  obtain ⟨ia,ha⟩ := crop h.1.le (le_add_of_nonneg_right hd.1.le) h.2.2.2 l
  refine ⟨ia,?_⟩
  rw [ha,intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]
  unfold second
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [hi]

end
end VortexM2.Edge
