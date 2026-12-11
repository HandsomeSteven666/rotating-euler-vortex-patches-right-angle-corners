import VortexM2.NewtonBall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Pi.Bounds

open Set
namespace VortexM2

/-- Primitive `Φ(s) = s² (3/4 - (1/2) log s)` of `t ↦ t (1 - log t)`. -/
noncomputable def modulusPrimitive (s : ℝ) : ℝ :=
  if s = 0 then 0 else s ^ 2 * (3 / 4 - Real.log s / 2)

theorem modulusPrimitive_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt modulusPrimitive (s * (1 - Real.log s)) s := by
  have hev : modulusPrimitive =ᶠ[nhds s] fun t => t ^ 2 * (3 / 4 - Real.log t / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    simp [modulusPrimitive, (show (0 : ℝ) < t from ht).ne']
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  have h1 := hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun t => 3 / 4 - Real.log t / 2) (-(s⁻¹ / 2)) s := by
    simpa using ((Real.hasDerivAt_log hs.ne').div_const (2 : ℝ)).const_sub (3 / 4 : ℝ)
  convert h1.mul h2 using 1
  field_simp [hs.ne']
  ring

/-- Scalar integrating-factor MVT bound for `f'(τ) + w f(τ) = g(τ)` with `f(0) = 0`. -/
theorem linear_ode_unit_bound {f g : ℝ → ℝ} {w M : ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g τ - w * f τ) τ)
    (hf0 : f 0 = 0)
    (hg : ∀ τ ∈ Ioo (0 : ℝ) 1, |g τ| ≤ M) :
    |f 1| ≤ Real.exp |w| * M := by
  let k : ℝ → ℝ := fun τ => Real.exp ((τ - 1) * w) * f τ
  let C : ℝ := Real.exp |w| * M
  have hkc : ContinuousOn k (Icc 0 1) :=
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn.mul hf
  have hkd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt k (Real.exp ((τ - 1) * w) * g τ) τ := by
    intro τ hτ
    have he : HasDerivAt (fun t => Real.exp ((t - 1) * w)) (Real.exp ((τ - 1) * w) * w) τ := by
      have hlin : HasDerivAt (fun t => (t - 1) * w) w τ := by
        simpa using ((hasDerivAt_id τ).sub_const (1 : ℝ)).mul_const w
      simpa [mul_comm] using (Real.hasDerivAt_exp ((τ - 1) * w)).comp τ hlin
    convert he.mul (hd τ hτ) using 1
    ring
  have hkb : ∀ τ ∈ Ioo (0 : ℝ) 1, |Real.exp ((τ - 1) * w) * g τ| ≤ C := by
    intro τ hτ
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp ((τ - 1) * w) ≤ Real.exp |w| := by
      apply Real.exp_le_exp.mpr
      have h1 : (τ - 1) * w ≤ |(τ - 1) * w| := le_abs_self _
      have h2 : |τ - 1| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [abs_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (abs_nonneg w) h2)
    exact mul_le_mul hexp (hg τ hτ) (abs_nonneg _) (Real.exp_pos _).le
  have hplus : AntitoneOn (fun τ => k τ - C * τ) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (hkc.sub (continuousOn_const.mul continuousOn_id))
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      exact ((hkd τ hτ').sub (by simpa using (hasDerivAt_id τ).const_mul C)).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      linarith [(abs_le.mp (hkb τ hτ')).2]
  have hminus : AntitoneOn (fun τ => -k τ - C * τ) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (hkc.neg.sub (continuousOn_const.mul continuousOn_id))
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      exact (((hkd τ hτ').neg).sub (by simpa using (hasDerivAt_id τ).const_mul C)).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      linarith [(abs_le.mp (hkb τ hτ')).1]
  have h1 := hplus (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 := hminus (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [k, C] at h1 h2
  simp only [sub_self, zero_mul, Real.exp_zero, one_mul, hf0, mul_zero, mul_one, sub_zero, neg_zero] at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Backward integrating-factor bound (Lemma `lem:recover-Y0` scalar form):
if `f'(τ) + w f(τ) = g(τ)` on `(0, 1)` and `|g(τ)| ≤ B + C * τ * δ * (1 - log(τ * δ))`,
then `|f(0)| ≤ exp(|w|) * (|f(1)| + B + C * Φ(δ) / δ)`. -/
theorem linear_ode_backward_recovery {f g : ℝ → ℝ} {w B C δ : ℝ}
    (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g τ - w * f τ) τ)
    (hg : ∀ τ ∈ Ioo (0 : ℝ) 1, |g τ| ≤ B + C * (τ * δ) * (1 - Real.log (τ * δ))) :
    |f 0| ≤ Real.exp |w| * (|f 1| + B + C * (modulusPrimitive δ / δ)) := by
  let h : ℝ → ℝ := fun τ => Real.exp (τ * w) * f τ
  let M : ℝ → ℝ := fun τ => Real.exp |w| * (B * τ + C * (modulusPrimitive (τ * δ) / δ))
  have hM_cont : ContinuousOn M (Icc 0 1) := by
    have hΦ : ContinuousOn (fun τ => modulusPrimitive (τ * δ)) (Icc 0 1) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
      · have hlim : Filter.Tendsto (fun s : ℝ => s ^ 2 * (3 / 4 - Real.log s / 2))
            (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by positivity), ?_⟩
          intro s hs hdist
          have hs0 : 0 < s := hs
          rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hdist
          have hs1 : s < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
          have hsε : s < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
          have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1.le
          have hlog_lo : -Real.log s ≤ s⁻¹ := by
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
            rw [Real.log_inv] at this
            linarith
          have hs2_log : |s ^ 2 * (3 / 4 - Real.log s / 2)| ≤ 2 * s := by
            have hnonneg : 0 ≤ s ^ 2 * (3 / 4 - Real.log s / 2) :=
              mul_nonneg (sq_nonneg s) (by linarith)
            rw [abs_of_nonneg hnonneg]
            have h1 : s ^ 2 * (-Real.log s) ≤ s := by
              have := mul_le_mul_of_nonneg_left hlog_lo (sq_nonneg s)
              have heq : s ^ 2 * s⁻¹ = s := by field_simp [hs0.ne']; ring
              linarith
            have h2 : s ^ 2 ≤ s := by nlinarith
            linarith
          rw [Real.dist_eq, sub_zero]
          linarith
        have hcomp : Filter.Tendsto (fun τ : ℝ => modulusPrimitive (τ * δ))
            (nhdsWithin 0 (Icc 0 1)) (nhds (modulusPrimitive (0 * δ))) := by
          simp only [zero_mul, modulusPrimitive, ↓reduceIte]
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim
          obtain ⟨η, hη, hlimη⟩ := hlim ε hε
          refine ⟨η / δ, div_pos hη hδ, ?_⟩
          intro τ hτ hdist
          rcases eq_or_lt_of_le hτ.1 with rfl | hτp
          · simp [modulusPrimitive, hε]
          · have hτδ : 0 < τ * δ := mul_pos hτp hδ
            have hd' : dist (τ * δ) 0 < η := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hτδ]
              rw [Real.dist_eq, sub_zero, abs_of_pos hτp] at hdist
              exact (lt_div_iff₀ hδ).mp hdist
            have hval := hlimη hτδ hd'
            simpa [modulusPrimitive, hτδ.ne'] using hval
        exact hcomp
      · have hτδ : 0 < τ * δ := mul_pos hτpos hδ
        have hdΦ := (modulusPrimitive_hasDerivAt hτδ).comp τ ((hasDerivAt_id τ).mul_const δ)
        exact hdΦ.continuousAt.continuousWithinAt
    exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (hΦ.div_const δ))))
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.mul hf
  -- Show (h τ - M τ) is antitone and (-h τ - M τ) is antitone on [0, 1]
  have hM_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt M (Real.exp |w| * (B + C * (τ * δ) * (1 - Real.log (τ * δ)))) τ := by
    intro τ hτ
    have hτδ : 0 < τ * δ := mul_pos hτ.1 hδ
    have d1 : HasDerivAt (fun t => B * t) B τ := by simpa using (hasDerivAt_id τ).const_mul B
    have d2 : HasDerivAt (fun t => modulusPrimitive (t * δ))
        ((τ * δ) * (1 - Real.log (τ * δ)) * δ) τ := by
      simpa using (modulusPrimitive_hasDerivAt hτδ).comp τ ((hasDerivAt_id τ).mul_const δ)
    have d3 : HasDerivAt (fun t => C * (modulusPrimitive (t * δ) / δ))
        (C * ((τ * δ) * (1 - Real.log (τ * δ)))) τ := by
      convert (d2.div_const δ).const_mul C using 1
      field_simp [hδ.ne']
    convert (d1.add d3).const_mul (Real.exp |w|) using 1
    ring
  have hh_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt h (Real.exp (τ * w) * g τ) τ := by
    intro τ hτ
    have he : HasDerivAt (fun t => Real.exp (t * w)) (Real.exp (τ * w) * w) τ := by
      have hlin : HasDerivAt (fun t => t * w) w τ := by simpa using (hasDerivAt_id τ).mul_const w
      simpa [mul_comm] using (Real.hasDerivAt_exp (τ * w)).comp τ hlin
    convert he.mul (hd τ hτ) using 1
    ring
  have hbound : ∀ τ ∈ Ioo (0 : ℝ) 1,
      |Real.exp (τ * w) * g τ| ≤ Real.exp |w| * (B + C * (τ * δ) * (1 - Real.log (τ * δ))) := by
    intro τ hτ
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (τ * w) ≤ Real.exp |w| := by
      apply Real.exp_le_exp.mpr
      have h1 : τ * w ≤ |τ * w| := le_abs_self _
      rw [abs_mul, abs_of_pos hτ.1] at h1
      exact h1.trans (mul_le_of_le_one_left (abs_nonneg w) hτ.2.le)
    exact mul_le_mul hexp (hg τ hτ) (abs_nonneg _) (Real.exp_pos _).le
  have hplus : AntitoneOn (fun τ => h τ - M τ) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (hh_cont.sub hM_cont)
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      exact ((hh_deriv τ hτ').sub (hM_deriv τ hτ')).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      linarith [(abs_le.mp (hbound τ hτ')).2]
  have hminus : AntitoneOn (fun τ => -h τ - M τ) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (hh_cont.neg.sub hM_cont)
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      exact (((hh_deriv τ hτ').neg).sub (hM_deriv τ hτ')).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hτ
      linarith [(abs_le.mp (hbound τ hτ')).1]
  -- Wait: h(1) - M(1) ≤ h(0) - M(0) gives h(1) - h(0) ≤ M(1) - M(0)!
  -- We need |h(0) - h(1)| ≤ M(1) - M(0), which uses BOTH h(τ) - M(τ) antitone (h(1) - h(0) ≤ M(1))
  -- AND (-h(τ) - M(τ)) antitone (h(0) - h(1) ≤ M(1))!
  have hle1 := hplus (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hle2 := hminus (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only at hle1 hle2
  have hM0 : M 0 = 0 := by simp [M, modulusPrimitive]
  have hh0 : h 0 = f 0 := by simp [h]
  have hh1 : |h 1| ≤ Real.exp |w| * |f 1| := by
    simp only [h, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self w)) (abs_nonneg _)
  have hdiff : |h 0 - h 1| ≤ M 1 := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |h 0| ≤ |h 1| + |h 0 - h 1| := by
    have := abs_add_le (h 1) (h 0 - h 1)
    simpa [add_sub_cancel] using this
  have hM1 : M 1 = Real.exp |w| * (B + C * (modulusPrimitive δ / δ)) := by
    simp [M]
  calc
    |f 0| = |h 0| := by rw [hh0]
    _ ≤ |h 1| + |h 0 - h 1| := htri
    _ ≤ Real.exp |w| * |f 1| + M 1 := add_le_add hh1 hdiff
    _ = Real.exp |w| * (|f 1| + B + C * (modulusPrimitive δ / δ)) := by rw [hM1]; ring

/-- Numerical scalar inequality for Step 5 of Theorem `thm:moduli` (wide-cone version, m = 2):
for `0 < r ≤ 1/100`, `b ≤ 1`, `C_b ≤ 650`, `N₀ ≤ 20`,
`(1 + b * π * r * exp(b * π * r)) * C_b * r * (1 - log r) + b * π * r * exp(b * π * r) * N₀ ≤ 750 * r * (1 - log r)`. -/
theorem off_solution_scalar_cap_wide {b r Cb N0 : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hCb0 : 0 ≤ Cb) (hCb : Cb ≤ 650) (hN0 : 0 ≤ N0) (hN : N0 ≤ 20) :
    (1 + b * Real.pi * r * Real.exp (b * Real.pi * r)) * (Cb * r * (1 - Real.log r)) +
      b * Real.pi * Real.exp (b * Real.pi * r) * N0 * r ≤ 750 * r * (1 - Real.log r) := by
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hbπr : b * Real.pi * r ≤ 315 / 10000 := by
    have h1 : b * Real.pi ≤ 1 * 3.15 := mul_le_mul hb1 hpi_lt.le hpi_pos.le (by norm_num)
    have h2 := mul_le_mul h1 hr1 hr0.le (by norm_num)
    linarith
  have hexp : Real.exp (b * Real.pi * r) ≤ 1033 / 1000 := by
    have h1 := Real.exp_le_exp.mpr hbπr
    have h2 : Real.exp (315 / 10000 : ℝ) ≤ (1 - 315 / 10000 : ℝ)⁻¹ := by
      have hneg := Real.add_one_le_exp (-(315 / 10000 : ℝ))
      rw [Real.exp_neg] at hneg
      have hpos : (0 : ℝ) < 1 - 315 / 10000 := by norm_num
      have := inv_anti₀ hpos (by linarith : 1 - 315 / 10000 ≤ (Real.exp (315 / 10000 : ℝ))⁻¹)
      simpa [inv_inv] using this
    exact h1.trans (h2.trans (by norm_num))
  have hlog_ge : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  have hterm1 : b * Real.pi * r * Real.exp (b * Real.pi * r) ≤ 33 / 1000 := by
    have := mul_le_mul hbπr hexp (Real.exp_pos _).le (by norm_num)
    linarith
  have hterm2 : b * Real.pi * Real.exp (b * Real.pi * r) * N0 ≤ 66 := by
    have h1 : b * Real.pi ≤ 3.15 := by nlinarith
    have h2 : b * Real.pi * Real.exp (b * Real.pi * r) ≤ 3.15 * (1033 / 1000) :=
      mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)
    have h3 : b * Real.pi * Real.exp (b * Real.pi * r) * N0 ≤ (3.15 * (1033 / 1000)) * 20 :=
      mul_le_mul h2 hN hN0 (by norm_num)
    linarith
  have hA : (1 + b * Real.pi * r * Real.exp (b * Real.pi * r)) * (Cb * r * (1 - Real.log r)) ≤
      (1 + 33 / 1000) * (650 * r * (1 - Real.log r)) := by
    have h1 : 1 + b * Real.pi * r * Real.exp (b * Real.pi * r) ≤ 1 + 33 / 1000 := by linarith
    have h2 : Cb * r * (1 - Real.log r) ≤ 650 * r * (1 - Real.log r) := by
      have : Cb * r ≤ 650 * r := mul_le_mul_of_nonneg_right hCb hr0.le
      exact mul_le_mul_of_nonneg_right this (by linarith)
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have hB : b * Real.pi * Real.exp (b * Real.pi * r) * N0 * r ≤ 66 * r * (1 - Real.log r) := by
    have h1 : b * Real.pi * Real.exp (b * Real.pi * r) * N0 * r ≤ 66 * r :=
      mul_le_mul_of_nonneg_right hterm2 hr0.le
    have h2 : 66 * r ≤ 66 * r * (1 - Real.log r) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 66 * r by positivity)
      linarith
    exact h1.trans h2
  nlinarith [mul_nonneg hr0.le (show 0 ≤ 1 - Real.log r by linarith)]

#print axioms modulusPrimitive_hasDerivAt
#print axioms linear_ode_unit_bound
#print axioms linear_ode_backward_recovery
#print axioms off_solution_scalar_cap_wide
end VortexM2
