import VortexM2.WedgeUpperPoint

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def total (m : ℕ) (t : ℝ) := ∫ y in (0:ℝ)..t, wedge m t y

theorem wc (m : ℕ) (t : ℝ) : Continuous (wedge m t) :=
  ((weight_cont m).mul continuous_const).sub ((weight_cont m).mul continuous_id')

theorem total_id (hm : 1 ≤ m) (ht : 0 < t) :
    (2/m)*total m t = t-height m t := by
  have he : (∫ y in (0:ℝ)..t, weight m y*y) = rectPotential (2/m) t := by
    rw [intervalIntegral.integral_of_le ht.le]
    exact rect_total hm ht.le
  have hu : (2/m)*height m t = 1-weight m t :=
    mul_div_cancel₀ _ (Vertical.rate_pos hm).ne'
  unfold total wedge
  rw [intervalIntegral.integral_sub
    (((weight_cont m).mul continuous_const).intervalIntegrable _ _)
    (((weight_cont m).mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,weight_integral hm,he]
  linarith only [congrArg (fun a => a*t) hu,Vertical.rect_id hm t]

theorem total_min (hm : 9 ≤ m) (ht : t ∈ Ioc 0 (capFor m)) : t^2/8 ≤ total m t := by
  have hi : (∫ y in (0:ℝ)..t, (1/4)*(t-y)) ≤ total m t := by
    apply intervalIntegral.integral_mono_on ht.1.le
      ((continuous_const.mul (continuous_const.sub continuous_id')).intervalIntegrable _ _)
      ((wc m t).intervalIntegrable _ _)
    intro y hy
    exact (mul_le_mul_of_nonneg_right (heavy hm (hy.2.trans ht.2))
      (sub_nonneg.mpr hy.2)).trans_eq (mul_sub _ _ _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id] at hi
  linarith only [hi]

theorem integrated (m : ℕ) (ht : t ∈ Ioc 0 6) :
    Integrable (top m t) (heightMeasure 12) ∧
    (∫ y, top m t y ∂heightMeasure 12) ≤ t^2/3 - 4*Real.pi*total m t := by
  have hp := ht.1
  obtain ⟨ha,he⟩ := clip_ok (continuous_const (y := t/20))
    (show 2*t ∈ Ioc 0 12 from ⟨by positivity,by linarith [ht.2]⟩)
  obtain ⟨hb,hf⟩ := clip_ok (continuous_const (y := 4*Real.pi*t))
    (show t/100 ∈ Ioc 0 12 from ⟨by positivity,by linarith [ht.2]⟩)
  obtain ⟨hc,hh⟩ := clip_ok ((continuous_const (y := 4*Real.pi)).mul (wc m t))
    (show t ∈ Ioc 0 12 from ⟨hp,by linarith [ht.2]⟩)
  refine ⟨(ha.add hb).sub hc,?_⟩
  have hab : Integrable (fun y => clip (2*t) (fun _ => t/20) y +
      clip (t/100) (fun _ => 4*Real.pi*t) y) (heightMeasure 12) := ha.add hb
  unfold top
  rw [integral_sub hab hc,integral_add ha hb,he,hf,hh,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    intervalIntegral.integral_const_mul,total]
  linarith only [mul_le_mul_of_nonneg_right pi4.le (sq_nonneg t),sq_nonneg t]

theorem high (hm : 9 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (hd' : 1000000*d ≤ t)
    (ht : t ∈ Ioc 0 (capFor m)) (hg : Monotone G) (hc : Cap G (capFor m) k)
    (h : G d = t) (hf : flux m G ≤ height m (capFor m)) : H m G d t < 0 := by
  have hm' : 1 ≤ m := by omega
  have hm6 : capFor m ≤ 6 := by linarith [(Barrier.caps hm).2]
  have hu : Cap G 12 k := fun s hs => ⟨(hc s hs).1,
    (hc s hs).2.1.trans (by linarith),(hc s hs).2.2⟩
  obtain ⟨hi,he⟩ := Wedge.balance hd hg hu m t
  obtain ⟨hj,hj'⟩ := integrated m (show t ∈ Ioc 0 6 from ⟨ht.1,ht.2.trans hm6⟩)
  have hz : Cut G d t := by rw [← h]; exact at_cut hg d
  have hh := le_trans (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure 12, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 12) measurableSet_Ioc] with y hy hy'
    exact Wedge.top_bound m hd hd' (ht.2.trans hm6) hg hz hy' hy)) hj'
  rw [he,← total_id hm' ht.1] at hh
  have hh' : (2/m)*flux m G ≤ 3/4 := by
    have hb := Vertical.rate_pos hm'
    have hf' := mul_le_mul_of_nonneg_left hf hb.le
    rw [height,mul_div_cancel₀ _ hb.ne'] at hf'
    linarith only [hf',heavy hm (le_refl (capFor m))]
  have hv := total_min hm ht
  have hp := sq_pos_of_pos ht.1
  have hx : 0 < total m t := by linarith
  have h1 := mul_le_mul_of_nonneg_right hh' (mul_pos Real.pi_pos hx).le
  have h2 := mul_lt_mul_of_pos_right Real.pi_gt_three hx
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hh,hv,hp,h1,h2]
#print axioms high

end
end VortexM2.Wedge
