import VortexM2.AngleFold

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def pairSum (f : ℝ → ℝ → ℝ) (r d t y : ℝ) :=
  (Real.pi-r)*(2*t) + 2*(mean y-f y r) - 2*mean (t-y) +
    f (t-y) (r-d) + f (t-y) (r+d)

theorem log_pair (r d t : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    (∫ s in r..Real.pi, kernelW d t s y) = pairSum integ r d t y := by
  have ht := sub_ne_zero.mpr hne
  have h := log_kernelN_continuous ht
  have i := (continuous_const : Continuous (fun _ : ℝ => 2*t)).intervalIntegrable (μ := volume) r Real.pi
  have j := ((log_kernelN_continuous hy.ne').intervalIntegrable (μ := volume) r Real.pi).const_mul (2:ℝ)
  have k := (h.comp (continuous_id'.sub continuous_const :
    Continuous (fun s : ℝ => s-d))).intervalIntegrable (μ := volume) r Real.pi
  have l := (h.comp (continuous_id'.add continuous_const :
    Continuous (fun s : ℝ => s+d))).intervalIntegrable (μ := volume) r Real.pi
  simp only [Function.comp_def] at k l
  change (∫ s in r..Real.pi, 2*t+2*Real.log (kernelN s y) -
    Real.log (kernelN (s-d) (t-y)) - Real.log (kernelN (s+d) (t-y))) = _
  rw [intervalIntegral.integral_sub ((i.add j).sub k) l,intervalIntegral.integral_sub (i.add j) k,
    intervalIntegral.integral_add i j,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (fun x => Real.log (kernelN x (t-y))) d,
    intervalIntegral.integral_comp_add_right (fun x => Real.log (kernelN x (t-y))) d,difference hy.ne',half hy.ne',difference ht,difference ht]
  have hf := flip ht (Real.pi-d)
  rw [show 2*Real.pi-(Real.pi-d) = Real.pi+d by ring] at hf
  unfold pairSum
  linarith only [hf]

theorem pair_error (n : ℕ) (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi)
    (ht : t ∈ Icc 0 (9/5)) (hy : y ∈ Ioc 0 (9/5)) (hne : t ≠ y) :
    |pairSum integ r d t y - pairSum (fold n) r d t y| ≤ 4*fee n := by
  have hu : |t-y| ≤ 9/5 := abs_le.mpr ⟨by linarith [ht.1,hy.2],by linarith [ht.2,hy.1]⟩
  have h := abs_le.mp (error_fold n (x := r) ⟨by linarith [hr.1,Real.pi_pos],
    by linarith [hr.2,Real.pi_pos]⟩ (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne')
  have hl := abs_le.mp (error_fold n (x := r-d)
    ⟨by linarith [hr.1,hd.2],by linarith [hr.2,hd.1,Real.pi_pos]⟩ hu (sub_ne_zero.mpr hne))
  have hh := abs_le.mp (error_fold n (x := r+d)
    ⟨by linarith [hr.1,hd.1,Real.pi_pos],by linarith [hr.2,hd.2]⟩ hu (sub_ne_zero.mpr hne))
  unfold pairSum
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hl.1,hl.2,hh.1,hh.2]

end
end VortexM2.Angle
