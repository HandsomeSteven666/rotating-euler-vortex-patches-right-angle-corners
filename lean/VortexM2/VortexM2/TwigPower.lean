import VortexM2.SapFixed

open Set MeasureTheory Filter
namespace VortexM2.Twig
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

/-- Keep the full integrable power instead of bounding every mode by h/s. -/
theorem gain (hh : h ∈ Ioc 0 Real.pi) (n : ℕ) :
    IntervalIntegrable (fun s => (n:ℝ)*(h/s)^(n+1)) volume h Real.pi ∧
    (∫ s in h..Real.pi, (n:ℝ)*(h/s)^(n+1)) ≤ h := by
  have hp := hh.1
  have hu : ContinuousOn (fun s => h/s) (Icc h Real.pi) :=
    continuousOn_const.div continuousOn_id fun _ hs => (hp.trans_le hs.1).ne'
  have hi : IntervalIntegrable (fun s => (n:ℝ)*(h/s)^(n+1)) volume h Real.pi :=
    (continuousOn_const.mul (hu.pow (n+1))).intervalIntegrable_of_Icc hh.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => h*(h/y)^n)
    (fun s hs => Sap.power_deriv h
      (hp.trans_le ((uIcc_of_le hh.2 ▸ hs : s ∈ Icc h Real.pi).1)) n) hi.neg
  simp only [intervalIntegral.integral_neg,div_self hp.ne',one_pow,mul_one] at he
  refine ⟨hi,?_⟩
  linarith only [he,show 0 ≤ h*(h/Real.pi)^n by positivity]

theorem bound (hm : m ∈ Icc 2 3) (hf : Measurable F)
    (hh : h ∈ Ioc 0 Real.pi) (n : ℕ) :
    (n:ℝ)*|moment m F h (n+1)| ≤ 3*(2/5)^(n+1)*h := by
  have hp := hh.1
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hi := mode_interval (le_trans (by decide) hm.1) hf hp le_rfl hh.2 le_rfl (n+1)
  have ht := gain hh n
  rw [moment_interval hp hh.2,← abs_of_nonneg hn,← abs_mul,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hh.2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.2 (by positivity : (0:ℝ) ≤ 3*(2/5)^(n+1)))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh.2 (hi.const_mul _).abs (ht.1.const_mul _) ?_
  intro s hs
  have hh' := hp.trans_le hs.1
  rw [Relay.scale_modes hh' h,abs_mul,abs_mul,abs_of_nonneg hn,
    abs_of_nonneg (by positivity : 0 ≤ (h/s)^(n+1))]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (Sap.modes_bound hm ⟨hh',hs.2⟩ F (n+1)) (by positivity : 0 ≤ (n:ℝ)*(h/s)^(n+1))).trans_eq
    (by ring)

end
end VortexM2.Twig
