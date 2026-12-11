import VortexM2.HeightShift

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem sinh_ratio_tendsto :
    Tendsto (fun s : ℝ => Real.sinh s/s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh (0:ℝ)).tendsto_slope_zero_right
  simpa only [zero_add, Real.cosh_zero, Real.sinh_zero, sub_zero, smul_eq_mul, div_eq_mul_inv,
    mul_comm] using h

theorem sin_half_ratio_tendsto :
    Tendsto (fun s : ℝ => Real.sin (s/2)/s) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  have ha : HasDerivAt (fun s : ℝ => s/2) (1/2) 0 := (hasDerivAt_id (0:ℝ)).div_const 2
  have hs : HasDerivAt Real.sin 1 ((fun s : ℝ => s/2) 0) := by
    simpa using Real.hasDerivAt_sin (0:ℝ)
  have h := (hs.comp 0 ha).tendsto_slope_zero_right
  simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem scale_height_ratio_tendsto {G : ℝ → ℝ}
    (hG : Tendsto (fun s : ℝ => G s/s) (𝓝[>] (0:ℝ)) (𝓝 1)) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun s : ℝ => Real.sinh (c*G s)/s) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hG0 : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hG.mul hs
    simpa only [one_mul] using h.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ (ne_of_gt (show s>0 from hs)))
  have hPos := hG.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
  have hGpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < G s := by
    filter_upwards [self_mem_nhdsWithin, hPos] with s hs hp
    simpa only [zero_mul] using (lt_div_iff₀ (show s>0 from hs)).mp hp
  have hg0 : Tendsto (fun s => c*G s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using hG0.const_mul c,
        hGpos.mono (fun s hs => mul_pos hc hs)⟩
  have hratio := sinh_ratio_tendsto.comp hg0
  have hqs : Tendsto (fun s => c*(G s/s)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    simpa only [mul_one] using hG.const_mul c
  have hh := hratio.mul hqs
  simp only [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hGpos, self_mem_nhdsWithin] with s hgs hs
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_cancel₀ _ (mul_pos hc hgs).ne']

theorem kernelU_endpoint_leading {G : ℝ → ℝ}
    (hG : Tendsto (fun s : ℝ => G s/s) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun s : ℝ => s*(Real.exp (-(G s))*kernelU s (G s)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hhalf := scale_height_ratio_tendsto hG (1/2) (by positivity)
  have hone := scale_height_ratio_tendsto hG 1 (by positivity)
  simp only [one_mul] at hone
  have hsh : Tendsto (fun s : ℝ => Real.sinh (G s/2)/s) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    simpa only [show ∀ x : ℝ, 1/2*x=x/2 from fun x => by ring] using hhalf
  have hsq := (hsh.pow 2).add (sin_half_ratio_tendsto.pow 2)
  have hN : Tendsto (fun s => kernelN s (G s)/s^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hh := hsq.const_mul 2
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [kernelN_as_amplitude,heightAmp_sq]
    ring
  have hratio := hone.div hN one_ne_zero
  have hS : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hG0 : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [one_mul] using (hG.mul hS).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ (ne_of_gt (show s>0 from hs)))
  have hGneg : Tendsto (fun s => -(G s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [neg_zero] using hG0.neg
  have he := (Real.continuous_exp.continuousAt (x:=0)).tendsto.comp hGneg
  simp only [neg_zero,Real.exp_zero] at he
  have hh := (hS.add hratio).mul he
  simp only [one_div, inv_one,zero_add,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (show s>0 from hs)
  unfold kernelU
  simp only [Function.comp_apply]
  rw [mul_left_comm s, mul_comm (Real.exp (-G s))]
  apply congrArg₂ (· * ·) ?_ rfl
  dsimp only
  by_cases hNz : kernelN s (G s) = 0
  · simp [hNz]
  · field_simp [hs0, hNz]
    ring

theorem weighted_Uy_source_balance (s b : ℝ) (hc : Real.cos s < 1) :
    (∫ y in (0:ℝ)..b, Real.exp (-y)*kernelUy s y) =
      Real.exp (-b)*kernelU s b-1+(∫ y in (0:ℝ)..b, Real.exp (-y)*kernelU s y) := by
  have hne (y : ℝ) : kernelN s y ≠ 0 := kernelN_ne_of_cos_lt hc y
  have hN : Continuous (kernelN s) := Real.continuous_cosh.sub continuous_const
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div hN hne)
  have hUy : Continuous (kernelUy s) :=
    (continuous_const.sub (Real.continuous_cosh.mul continuous_const)).div (hN.pow 2)
      (fun y => pow_ne_zero _ (hne y))
  have he : Continuous (fun y : ℝ => Real.exp (-y)) := Real.continuous_exp.comp continuous_neg
  have hD (y : ℝ) : HasDerivAt (fun x => Real.exp (-x)*kernelU s x)
      (Real.exp (-y)*kernelUy s y-Real.exp (-y)*kernelU s y) y := by
    convert ((hasDerivAt_id y).neg.exp).mul (kernelU_deriv_source s y (hne y)) using 1
    simp only [id, mul_one, mul_neg]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y)
    (((he.mul hUy).sub (he.mul hU)).intervalIntegrable (μ := volume) (0:ℝ) b)
  rw [intervalIntegral.integral_sub ((he.mul hUy).intervalIntegrable (μ := volume) 0 b)
    ((he.mul hU).intervalIntegrable (μ := volume) 0 b)] at hi
  have hz : kernelU s 0 = 1 := by simp [kernelU]
  simp only [neg_zero, Real.exp_zero, one_mul, hz] at hi
  linarith

end VortexM2
#print axioms VortexM2.kernelU_endpoint_leading
#print axioms VortexM2.weighted_Uy_source_balance
