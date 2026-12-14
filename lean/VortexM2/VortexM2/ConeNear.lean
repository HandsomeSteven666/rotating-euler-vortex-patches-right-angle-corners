import VortexM2.MfoldEndpoint

/-! At angular distance d, use kd as scale in the logarithms, where
k ≥ 1 bounds the opening of the cone. Only a constant is lost. -/
open Set MeasureTheory
namespace VortexM2.Corner
open Sector
noncomputable section

variable {m : ℕ} {k d t : ℝ} {G : ℝ → ℝ}

theorem rescale {x z : ℝ} (hk : 1 ≤ k) (hd : 0 < d) (hdπ : 5*(k*d) ≤ Real.pi)
    (hx : x ≠ 0) (hxd : |x| ≤ 5*d) (hz : |z| ≤ 22*(k*d)) :
    |Real.log (kernelN x z / (k*d)^2)| ≤ nearLogCap + 2*|Real.log k| + 2*|Real.log (x/d)| := by
  have hk0 : 0 < k := by linarith
  have h := log_scaled_kernelN_abs_le (mul_pos hk0 hd) hdπ hx
    (hxd.trans (by nlinarith)) hz
  rw [show x/(k*d) = x/d/k by ring,Real.log_div (div_ne_zero hx hd.ne') hk0.ne'] at h
  linarith [abs_sub (Real.log (x/d)) (Real.log k)]

theorem near_uniform (hk : 1 ≤ k) {d t s y : ℝ} (hd : 0 < d) (hdπ : 5*(k*d) ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hs : 0 < s) (hnear : s ≤ 4*d)
    (hmiss : s ≠ d) (hy0 : 0 ≤ y) (hy : y ≤ k*s) :
    |kernelW d t s y| ≤ nearWEnvelope (s/d)+8*|Real.log k| := by
  have hkd : d ≤ k*d := le_mul_of_one_le_left hd.le hk
  have hky := hy.trans (mul_le_mul_of_nonneg_left hnear (by linarith))
  have hd5 : 5*d ≤ Real.pi := by linarith
  let A := Real.log (kernelN s y/(k*d)^2)
  let M := Real.log (kernelDminus d t s y/(k*d)^2)
  let P := Real.log (kernelDplus d t s y/(k*d)^2)
  have hy20 : |y| ≤ 22*(k*d) := by rw [abs_of_nonneg hy0]; linarith
  have hty22 : |t-y| ≤ 22*(k*d) := by rw [abs_le]; constructor <;> linarith
  have hs5 : |s| ≤ 5*d := by rw [abs_of_pos hs]; linarith
  have hm5 : |s-d| ≤ 5*d := by rw [abs_le]; constructor <;> linarith
  have hp5 : |s+d| ≤ 5*d := by rw [abs_le]; constructor <;> linarith
  have hA := rescale hk hd hdπ hs.ne' hs5 hy20
  have hM := rescale hk hd hdπ (sub_ne_zero.mpr hmiss) hm5 hty22
  have hP := rescale hk hd hdπ (show s+d ≠ 0 by linarith) hp5 hty22
  have hMA : |M| ≤ nearLogCap+2*|Real.log k|+2*|Real.log (s/d-1)| := by
    change |Real.log (kernelN (s-d) (t-y)/(k*d)^2)| ≤ _
    rwa [show (s-d)/d=s/d-1 by field_simp [hd.ne']] at hM
  have hPA : |P| ≤ nearLogCap+2*|Real.log k|+2*|Real.log (s/d+1)| := by
    change |Real.log (kernelN (s+d) (t-y)/(k*d)^2)| ≤ _
    rwa [show (s+d)/d=s/d+1 by field_simp [hd.ne']] at hP
  have hNpos (x z : ℝ) (hx : x ≠ 0) (hx5 : |x| ≤ 5*d) : kernelN x z ≠ 0 :=
    ((show 0 < 2/Real.pi^2*x^2 from mul_pos (by positivity) (sq_pos_of_ne_zero hx)).trans_le
      (kernelN_angular_minorant (hx5.trans hd5))).ne'
  have he : kernelW d t s y = 2*t+2*A-M-P := by
    have hN := hNpos s y hs.ne' hs5
    have hM : kernelDminus d t s y ≠ 0 := hNpos (s-d) (t-y) (sub_ne_zero.mpr hmiss) hm5
    have hP : kernelDplus d t s y ≠ 0 := hNpos (s+d) (t-y) (by linarith) hp5
    have hd2 := pow_ne_zero 2 (mul_pos (by linarith : 0 < k) hd).ne'
    simp only [A,M,P,kernelW, Real.log_div hN hd2, Real.log_div hM hd2, Real.log_div hP hd2]
    ring
  rw [he]
  have htri := (abs_sub (2*t+2*A-M) P).trans
    (add_le_add_right (abs_sub (2*t+2*A) M) _)
  have htri' := abs_add_le (2*t) (2*A)
  simp only [abs_mul, abs_of_nonneg ht0, abs_of_pos (by norm_num : 0<(2:ℝ))] at htri'
  change |A| ≤ _ at hA
  unfold nearWEnvelope
  linarith only [ht,hd5,hd,hA,hMA,hPA,htri,htri']


def extra (k : ℝ) := 8*|Real.log k| + (3*Real.pi+2)
def nearC (k : ℝ) := k*4*((∫ x in (0:ℝ)..4, nearWEnvelope x) + 4*extra k)

theorem near (hm : 2 ≤ m) (hk : 1 ≤ k) (hd : 0 < d) (hdπ : 5*(k*d) ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) {Y : ℝ} (hG : Cap G Y k)
    (hi : IntervalIntegrable (fun s => inner m d s (G s) t) volume 0 (4*d)) :
    |∫ s in (0:ℝ)..4*d, inner m d s (G s) t| ≤ nearC k*d^2 := by
  have h4 : 4*d ≤ Real.pi := by nlinarith
  have h4d : 0 ≤ 4*d := by positivity
  have hb : IntervalIntegrable (fun s => nearWEnvelope (s/d)) volume 0 (4*d) := by
    have h := nearWEnvelope_integrable.comp_mul_left d⁻¹
    simpa only [div_eq_mul_inv, inv_inv, zero_mul, mul_zero, mul_comm] using h
  have he : IntervalIntegrable (fun _ : ℝ => extra k) volume 0 (4*d) :=
    continuous_const.intervalIntegrable _ _
  have hh : (∫ s in (0:ℝ)..4*d, |inner m d s (G s) t|) ≤
      ∫ s in (0:ℝ)..4*d, (k*(4*d))*(nearWEnvelope (s/d)+extra k) := by
    simp_rw [intervalIntegral.integral_of_le h4d]
    apply integral_mono_ae hi.abs.1 (((hb.add he).const_mul _).1)
    have hn : ∀ᵐ s ∂(volume.restrict (Ioc 0 (4*d))), s ≠ d := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 (4*d))
      measurableSet_Ioc,hn] with s hs hne
    have hsp : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans h4⟩
    obtain ⟨hg,_,hgk⟩ := hG s hsp
    rw [mul_assoc,← Real.norm_eq_abs]
    apply integrated hg hgk hs.1
    · have := nearWEnvelope_nonneg (s/d)
      unfold extra
      positivity
    intro y hy
    have hw : |weight m y*kernelW d t s y| ≤ nearWEnvelope (s/d)+8*|Real.log k| := by
      rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le _ hy.1.le)).trans
        (near_uniform hk hd hdπ ht0 ht hs.1 hs.2 hne hy.1.le (hy.2.trans hgk))
    have hg' : |2*height m t| ≤ 4*d := by
      have h0 : 0 ≤ height m t := div_nonneg (sub_nonneg.mpr (weight_le m ht0)) (by positivity)
      rw [abs_of_nonneg (by positivity)]
      linarith [(height_gap hm ht0).1]
    rw [K,mul_sub,mul_left_comm (weight m y) (2*height m t)]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.le).trans
    rw [mul_add,abs_mul (2*height m t),mul_left_comm s |2*height m t|,extra,← add_assoc,mul_add]
    exact add_le_add (mul_le_mul hs.2 hw (abs_nonneg _) h4d)
      (mul_le_mul hg' (hu hsp hy.1.le) (mul_nonneg hs.1.le (abs_nonneg _)) h4d)
  refine (intervalIntegral.abs_integral_le_integral_abs h4d).trans (hh.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hb he,
    intervalIntegral.integral_const,smul_eq_mul,nearWEnvelope_scale hd,nearC]
  ring

#print axioms near
end
end VortexM2.Corner
