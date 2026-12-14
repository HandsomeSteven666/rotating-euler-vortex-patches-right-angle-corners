import VortexM2.VerticalBlock

open Set MeasureTheory
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s t : ℝ} {G : ℝ → ℝ}

theorem column_balance (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (G : ℝ → ℝ) (t q : ℝ) :
    cols G (signal m d t q) s =
      q*cols G (W m d t) s - (2*weight m t)*cols G (V m) s - colD m d s (G s) t := by
  obtain ⟨a,b,c⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hW := Reflected.w_cont m hd hs t
  have hp : Continuous (fun y => kernelPairSlope d t s y) := by
    have hh : Continuous (fun y : ℝ => t-y) := continuous_const.sub continuous_id
    have hi := Real.continuous_sinh.comp hh
    have hc := Real.continuous_cosh.comp hh
    exact (hi.div (hc.sub continuous_const) (fun y => kernelN_ne_of_cos_lt b (t-y))).add
      (hi.div (hc.sub continuous_const) (fun y => kernelN_ne_of_cos_lt c (t-y)))
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hV : Continuous (fun y => V m (s,y)) := (weight_cont m).mul hU
  have hi := (weight_cont m).mul (((continuous_const (y := (2:ℝ))).sub hp).sub
    ((continuous_const (y := 2*weight m t)).mul hU))
  have h0 := (hW.intervalIntegrable (μ := volume) 0 (G s)).const_mul q
  have h1 := (hV.intervalIntegrable (μ := volume) 0 (G s)).const_mul (2*weight m t)
  unfold cols colD
  rw [← balance hm d t s (G s) a b c,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub h0 h1,
    ← intervalIntegral.integral_sub (h0.sub h1) (hi.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  have he : pair d (t-y) s = kernelPairSlope d t s y := rfl
  simp only [signal,kernel,he,W,V]
  ring

theorem at_root (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 < t)
    (hG : Measurable G) (hg : Cap G M κ) (hz : H m G d t = 0) (q : ℝ) :
    (1/(4*Real.pi))*block M G (signal m d t q) =
      boundary m G d t + (q*height m t - weight m t)*flux m G := by
  obtain ⟨hi,he⟩ := colD_integral hm hd ht hG hg
  rw [hz,mul_zero,sub_zero] at he
  have hv : Integrable (V m) (rect M) := uint_rectangle _ _
  have hw := w_int m M t hd
  have hp : (1/(4*Real.pi))*(∫ s, cols G (W m d t) s ∂phaseMeasure) = height m t*flux m G := by
    rw [← block_eq hG hg hw,← potential_eq m hG hg hd t]
    exact sub_eq_zero.mp hz
  have hf := Source.flux_eq m hG hg
  rw [block_eq hG hg hv] at hf
  rw [block_eq hG hg (signal_int m _ _ _ hd)]
  have hq := (regular_ae d).mono (fun s hs => column_balance hm hd hs G t q)
  have h0 := (cols_int hG hg hw).const_mul q
  have h1 := (cols_int hG hg hv).const_mul (2*weight m t)
  have h01 : Integrable (fun s => q*cols G (W m d t) s - (2*weight m t)*cols G (V m) s)
      phaseMeasure := h0.sub h1
  have hq' : cols G (signal m d t q) =ᵐ[phaseMeasure] fun s =>
      q*cols G (W m d t) s - (2*weight m t)*cols G (V m) s - colD m d s (G s) t := hq
  rw [integral_congr_ae hq',integral_sub h01 hi,integral_sub h0 h1,
    integral_const_mul,integral_const_mul]
  change (1/(4*Real.pi))*(∫ s, colD m d s (G s) t ∂phaseMeasure) = _ at he
  linear_combination q*hp - he + weight m t*hf

end
end VortexM2.Vertical
