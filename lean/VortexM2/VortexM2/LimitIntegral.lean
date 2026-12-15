import VortexM2.LimitCost
import VortexM2.LimitNear

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {G : ℝ → ℝ} {Y : ℝ}

theorem far_bound (hm : 2 ≤ m) (hc : Cap G Y 5)
    (h : CloseToRay d t) (hs : s ∈ Icc (4*d) Real.pi) :
    |Sector.inner m d s (G s) t| ≤ budget d s := by
  have hd := h.phase.1
  have hp : 0 < s := by linarith only [hd,hs.1]
  have he : Regular d s := ⟨⟨hp,hs.2⟩,by linarith [hs.1],
    by linarith only [hs.2,h.tiny,Real.pi_gt_three]⟩
  obtain ⟨h0,_,h5⟩ := hc s he.1
  have ha : 0 ≤ budget d s := by
    have hl := h.pos
    unfold budget
    positivity
  have hh := integrated (s:=5*s) (κ:=1) h0 (by linarith) (by positivity)
    (fun y => weight m y*K m d t s y) ha
    (fun _ hy => far hm h ⟨he.1,hy.1.le,hy.2.trans h5⟩ he hs.1)
  rw [one_mul,Real.norm_eq_abs] at hh
  exact hh

theorem endpoint (hm : 2 ≤ m) (hG : Measurable G) (hc : Cap G Y 5)
    (h : CloseToRay d t) : |H m G d t| ≤ 2400*d^2 := by
  have hm1 : 1 ≤ m := by omega
  have hd := h.phase.1
  have hdπ : 5*d ≤ Real.pi := by linarith [h.tiny,Real.pi_gt_three]
  have ht0 := h.target.pos
  have ht : t ≤ 2*d := by linarith [h.target.ht.2]
  let J := fun s => Sector.inner m d s (G s) t
  have h4 : 4*d ≤ Real.pi := by linarith
  have hD : d ∈ Icc 0 Real.pi := ⟨hd.le,by linarith⟩
  have hi : IntegrableOn J (Ioc (0:ℝ) Real.pi) volume := inner_int hm1 hD ht0 hG hc
  have hi1 : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤4*d)]
    exact hi.mono_set (Ioc_subset_Ioc_right h4)
  have hi2 : IntervalIntegrable J volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hi.mono_set (Ioc_subset_Ioc_left (by positivity))
  have hn := near_integral_from_envelope hd hi1 (by
    intro s hs hsd
    obtain ⟨h0,_,h5⟩ := hc s ⟨hs.1,hs.2.trans h4⟩
    let A := 20*d*nearWEnvelope (s/d)+4*d*nearAngularCap
    have ha : 0 ≤ A := by
      have := nearWEnvelope_nonneg (s/d)
      unfold A nearAngularCap
      positivity
    have hp : 0 < 5*s := mul_pos (by norm_num) hs.1
    have hh := integrated (s := 5*s) (κ := 1) h0 (by linarith) hp
      (fun y => weight m y*K m d t s y) ha (fun y hy =>
        near_K hm hd hdπ ht0 ht hs.1 hs.2 hsd hy.1.le (hy.2.trans h5))
    rw [one_mul,Real.norm_eq_abs] at hh
    exact hh)
  obtain ⟨ib,hb⟩ := budget_int h.toZone
  have hf : |∫ s in (4*d)..Real.pi, J s| ≤ 3700*d^2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=J) h4).trans ?_
    exact (intervalIntegral.integral_mono_on h4 hi2.abs ib (fun _ hs => far_bound hm hc h hs)).trans hb
  rw [H_eq hm1 hD ht0 hG hc]
  change |(1/(4*Real.pi))*(∫ s in Ioc 0 Real.pi, J s)| ≤ _
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1/(4*Real.pi)),one_div,inv_mul_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  linarith only [hn,hf,mul_le_mul_of_nonneg_left near_cost (sq_nonneg d),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg d),sq_nonneg d]

theorem normalized (hm : 2 ≤ m) (hG : Measurable G) (hc : Cap G Y 5)
    (h : CloseToRay d (G d)) : |Low.traceF m G d| ≤ 2400/endpointWeight d := by
  have hd := h.phase.1
  have hl := h.pos
  rw [Low.traceF,Low.den,abs_div,abs_of_pos (mul_pos (pow_pos hd 2) hl),
    div_le_div_iff₀ (by positivity) hl]
  exact (mul_le_mul_of_nonneg_right (endpoint hm hG hc h) hl.le).trans_eq (by ring)

end
end VortexM2.Limit
