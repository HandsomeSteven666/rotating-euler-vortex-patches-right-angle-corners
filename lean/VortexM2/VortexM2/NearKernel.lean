import VortexM2.EndpointBounds

open MeasureTheory Set
namespace VortexM2

noncomputable def nearLogCap : ℝ :=
  Real.log (500*Real.cosh (5*Real.pi)) + |Real.log (2/Real.pi^2)|

theorem nearLogCap_nonneg : 0 ≤ nearLogCap := by
  unfold nearLogCap
  have h : 1 ≤ 500*Real.cosh (5*Real.pi) := by linarith [Real.one_le_cosh (5*Real.pi)]
  exact add_nonneg (Real.log_nonneg h) (abs_nonneg _)

theorem log_scaled_kernelN_abs_le {d x z : ℝ} (hd : 0 < d) (hdπ : 5*d ≤ Real.pi)
    (hx : x ≠ 0) (hxd : |x| ≤ 5*d) (hz : |z| ≤ 22*d) :
    |Real.log (kernelN x z / d^2)| ≤ nearLogCap + 2*|Real.log (x/d)| := by
  let C := Real.cosh (5*Real.pi)
  let c : ℝ := 2/Real.pi^2
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hc : 0 < c := by dsimp [c]; positivity
  have h5π : |z| ≤ 5*Real.pi := by linarith
  have hcosh := cosh_sub_one_quad (abs_nonneg z) h5π
  rw [Real.cosh_abs, sq_abs] at hcosh
  have hsqZ : z^2 ≤ (22*d)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hsqX : x^2 ≤ (5*d)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxd 2
  have hupper0 := one_sub_cos_le_quad x
  have hZ := mul_le_mul_of_nonneg_left hsqZ (show 0 ≤ C by linarith)
  have hNup : kernelN x z ≤ (500*C)*d^2 := by
    unfold kernelN
    dsimp only [C] at hZ hC ⊢
    nlinarith only [hcosh,hZ,hupper0,hsqX,mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg d)]
  have hlow := kernelN_angular_minorant (y := z) (hxd.trans hdπ)
  have hpos : 0 < c*(x/d)^2 := mul_pos hc (sq_pos_of_ne_zero (div_ne_zero hx hd.ne'))
  have hd2 : 0 < d^2 := by positivity
  have hl : c*(x/d)^2 ≤ kernelN x z/d^2 := by
    apply (le_div_iff₀ hd2).mpr
    have he : c*(x/d)^2*d^2=c*x^2 := by field_simp [hd.ne']
    exact he.trans_le hlow
  have hu : kernelN x z/d^2 ≤ 500*C :=
    (div_le_iff₀ hd2).mpr hNup
  have hlogU := Real.log_le_log (hpos.trans_le hl) hu
  have hlogL := Real.log_le_log hpos hl
  rw [Real.log_mul hc.ne' (pow_ne_zero _ (div_ne_zero hx hd.ne')), Real.log_pow] at hlogL
  norm_num at hlogL
  rw [abs_le]
  unfold nearLogCap
  have hL : 0 ≤ Real.log (500*C) := Real.log_nonneg (by linarith)
  constructor
  · linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log (x/d))]
  · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log (x/d))]

noncomputable def nearWEnvelope (x : ℝ) : ℝ :=
  4*Real.pi+4*nearLogCap+4*|Real.log x|+2*|Real.log (x-1)|+2*|Real.log (x+1)|

theorem nearWEnvelope_nonneg (x : ℝ) : 0 ≤ nearWEnvelope x := by
  unfold nearWEnvelope
  linarith [nearLogCap_nonneg, Real.pi_pos, abs_nonneg (Real.log x),
    abs_nonneg (Real.log (x-1)),abs_nonneg (Real.log (x+1))]

theorem nearWEnvelope_integrable :
    IntervalIntegrable nearWEnvelope volume 0 4 := by
  have hl : IntervalIntegrable Real.log volume 0 4 := intervalIntegral.intervalIntegrable_log'
  have hm := (log_shift_intervalIntegrable 1 0 4).abs
  have hp : IntervalIntegrable (fun x => |Real.log (x+1)|) volume 0 4 := by
    simpa only [sub_neg_eq_add] using (log_shift_intervalIntegrable (-1) 0 4).abs
  exact (((continuous_const.intervalIntegrable _ _).add (hl.abs.const_mul 4)).add (hm.const_mul 2)).add
    (hp.const_mul 2)

theorem near_kernelW_uniform {d t s y : ℝ} (hd : 0 < d) (hdπ : 5*d ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hs : 0 < s) (hnear : s ≤ 4*d)
    (hmiss : s ≠ d) (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |kernelW d t s y| ≤ nearWEnvelope (s/d) := by
  let A := Real.log (kernelN s y/d^2)
  let M := Real.log (kernelDminus d t s y/d^2)
  let P := Real.log (kernelDplus d t s y/d^2)
  have hy20 : |y| ≤ 22*d := by rw [abs_of_nonneg hy0]; linarith
  have hty22 : |t-y| ≤ 22*d := by rw [abs_le]; constructor <;> linarith
  have hs5 : |s| ≤ 5*d := by rw [abs_of_pos hs]; linarith
  have hm5 : |s-d| ≤ 5*d := by rw [abs_le]; constructor <;> linarith
  have hp5 : |s+d| ≤ 5*d := by rw [abs_le]; constructor <;> linarith
  have hA := log_scaled_kernelN_abs_le hd hdπ hs.ne' hs5 hy20
  have hM := log_scaled_kernelN_abs_le hd hdπ (sub_ne_zero.mpr hmiss) hm5 hty22
  have hP := log_scaled_kernelN_abs_le hd hdπ (show s+d ≠ 0 by linarith) hp5 hty22
  have hMA : |M| ≤ nearLogCap+2*|Real.log (s/d-1)| := by
    change |Real.log (kernelN (s-d) (t-y)/d^2)| ≤ _
    rwa [show (s-d)/d=s/d-1 by field_simp [hd.ne']] at hM
  have hPA : |P| ≤ nearLogCap+2*|Real.log (s/d+1)| := by
    change |Real.log (kernelN (s+d) (t-y)/d^2)| ≤ _
    rwa [show (s+d)/d=s/d+1 by field_simp [hd.ne']] at hP
  have hNpos (x z : ℝ) (hx : x ≠ 0) (hx5 : |x| ≤ 5*d) : kernelN x z ≠ 0 :=
    ((show 0 < 2/Real.pi^2*x^2 from mul_pos (by positivity) (sq_pos_of_ne_zero hx)).trans_le
      (kernelN_angular_minorant (hx5.trans hdπ))).ne'
  have he : kernelW d t s y = 2*t+2*A-M-P := by
    have hN := hNpos s y hs.ne' hs5
    have hM : kernelDminus d t s y ≠ 0 := hNpos (s-d) (t-y) (sub_ne_zero.mpr hmiss) hm5
    have hP : kernelDplus d t s y ≠ 0 := hNpos (s+d) (t-y) (by linarith) hp5
    have hd2 := pow_ne_zero 2 hd.ne'
    simp only [A,M,P,kernelW, Real.log_div hN hd2, Real.log_div hM hd2, Real.log_div hP hd2]
    ring
  rw [he]
  have htri := (abs_sub (2*t+2*A-M) P).trans
    (add_le_add_right (abs_sub (2*t+2*A) M) _)
  have htri' := abs_add_le (2*t) (2*A)
  simp only [abs_mul, abs_of_nonneg ht0, abs_of_pos (by norm_num : 0<(2:ℝ))] at htri'
  change |A| ≤ _ at hA
  unfold nearWEnvelope
  linarith only [ht,hdπ,hd,hA,hMA,hPA,htri,htri']

end VortexM2
#print axioms VortexM2.near_kernelW_uniform
