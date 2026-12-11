import VortexM2.WoodburyOperator
import VortexM2.NewtonBall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Pi.Bounds

open Set
open scoped BigOperators
namespace VortexM2

/-! # Tier 2 (1A Pure 3-Axiom Core): Single-Center Banach–Newton & Woodbury Closure for `m = 4` and `m = 3`

All theorems in this file depend ONLY on `[propext, Classical.choice, Quot.sound]`:
1. `radius34_log_upper`: exact bound `1 - Real.log (1 / 10000000) < 17118095651 / 1000000000`;
2. `single_center_newton_woodbury_exists`: general Banach-space single-center Newton–Woodbury
   existence and local uniqueness theorem (`∃! x ∈ closedBall 0 r, F x = 0`);
3. `m4_single_center_scalar_closure` & `m4_single_center_newton_exists`:
   exact scalar contraction (`q < 0.729676`), self-map slack (`> 2.245e-8`), transversality
   margin (`110 r (1 - log r) < a_*`), and unique root existence for `m = 4`;
4. `m3_single_center_scalar_closure` & `m3_single_center_newton_exists`:
   exact scalar contraction (`q < 0.828962`), self-map slack (`> 1.035e-8`), transversality
   margin (`110 r (1 - log r) < a_*`), and unique root existence for `m = 3`.
-/

/-- Common single-center Newton ball radius `r = 10⁻⁷` for `m = 3` and `m = 4`. -/
noncomputable def radius34 : ℝ := 1 / 10000000

/-- Exact upper bound `1 - log (10⁻⁷) < 17.118095651` via 18-term exponential series. -/
theorem radius34_log_upper :
    1 - Real.log radius34 < (17118095651 : ℝ) / 1000000000 := by
  let b : ℝ := 16118095651 / 1000000000
  let x : ℝ := b / 32
  let s : ℝ := ∑ i ∈ Finset.range 18, x ^ i / i.factorial
  have hx : 0 ≤ x := by norm_num [x, b]
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hse : s ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx 18
  have hp : s ^ 32 ≤ Real.exp b := by
    have H := pow_le_pow_left₀ hs hse 32
    rw [← Real.exp_nat_mul] at H
    have h32x : ((32 : ℕ) : ℝ) * x = b := by dsimp [x]; ring
    rwa [h32x] at H
  have hL : (10000000 : ℝ) < s ^ 32 := by
    norm_num [s, x, b, Finset.sum_range_succ, Nat.factorial_succ]
  have hlog : Real.log (10000000 : ℝ) < b :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (hL.trans_le hp)
  unfold radius34
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  dsimp [b] at hlog
  linarith

/-- General Banach-space single-center Newton–Woodbury existence and local uniqueness theorem:
for any `F : E → E` differentiable on `closedBall 0 r` with Woodbury preconditioner
`A = S_inv ∘ D_inv`, if `‖A‖ ≤ Γ`, `‖I - A D0‖ ≤ Z0`, `‖F 0‖ ≤ Y`,
`‖DF x - D0‖ ≤ Cstar * r * (1 - log r)` on `closedBall 0 r`,
`Z0 + Γ * Cstar * r * (1 - log r) ≤ q < 1`, and `Γ * Y + q * r ≤ r`,
then `F` has a unique zero `x ∈ closedBall 0 r`. -/
theorem single_center_newton_woodbury_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E))
    (D_op D_inv S_op S_inv P_N T M_res : E →L[ℝ] E)
    {r Γ Z0 Y Cstar q : ℝ}
    (hr : 0 < r) (hΓ_nn : 0 ≤ Γ) (_hY_nn : 0 ≤ Y) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hD_left : D_inv.comp D_op = ContinuousLinearMap.id ℝ E)
    (hD_right : D_op.comp D_inv = ContinuousLinearMap.id ℝ E)
    (hS_left : S_inv.comp S_op = ContinuousLinearMap.id ℝ E)
    (hS_right : S_op.comp S_inv = ContinuousLinearMap.id ℝ E)
    (hS_def : S_op = ContinuousLinearMap.id ℝ E + P_N.comp T)
    (hF_deriv : ∀ x ∈ Metric.closedBall (0 : E) r,
      HasFDerivWithinAt F (DF x) (Metric.closedBall (0 : E) r) x)
    (hGamma : ‖S_inv.comp D_inv‖ ≤ Γ)
    (hZ0 : ‖S_inv.comp ((ContinuousLinearMap.id ℝ E - P_N).comp T)‖ +
        ‖S_inv.comp D_inv‖ * ‖M_res‖ ≤ Z0)
    (hRes : ‖F 0‖ ≤ Y)
    (hMod : ∀ x ∈ Metric.closedBall (0 : E) r,
      ‖DF x - (D_op.comp (ContinuousLinearMap.id ℝ E + T) - M_res)‖ ≤
        Cstar * r * (1 - Real.log r))
    (hContr : Z0 + Γ * (Cstar * r * (1 - Real.log r)) ≤ q)
    (hBall : Γ * Y + q * r ≤ r) :
    ∃! x : E, x ∈ Metric.closedBall (0 : E) r ∧ F x = 0 := by
  let A : E →L[ℝ] E := S_inv.comp D_inv
  let D0 : E →L[ℝ] E := D_op.comp (ContinuousLinearMap.id ℝ E + T) - M_res
  let g : E → E := fun x => x - A (F x)
  have hA_inj : Function.Injective A :=
    woodbury_preconditioner_injective D_op D_inv S_op S_inv hD_right hS_right
  have hS_left' : S_inv.comp (ContinuousLinearMap.id ℝ E + P_N.comp T) =
      ContinuousLinearMap.id ℝ E := by
    rwa [← hS_def]
  have hOld : ‖ContinuousLinearMap.id ℝ E - A.comp D0‖ ≤ Z0 :=
    (woodbury_defect_norm_le D_op D_inv S_inv P_N T M_res hD_left hS_left').trans hZ0
  have hg_deriv : ∀ x ∈ Metric.closedBall (0 : E) r,
      HasFDerivWithinAt g (ContinuousLinearMap.id ℝ E - A.comp (DF x))
        (Metric.closedBall (0 : E) r) x := by
    intro x hx
    exact (hasFDerivWithinAt_id x (Metric.closedBall (0 : E) r)).sub
      (A.hasFDerivAt.comp_hasFDerivWithinAt x (hF_deriv x hx))
  have hg_norm : ∀ x ∈ Metric.closedBall (0 : E) r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ q := by
    intro x hx
    have hsplit : ContinuousLinearMap.id ℝ E - A.comp (DF x) =
        (ContinuousLinearMap.id ℝ E - A.comp D0) - A.comp (DF x - D0) := by
      ext v; simp [map_sub]
    rw [hsplit]
    have htri := norm_sub_le (ContinuousLinearMap.id ℝ E - A.comp D0) (A.comp (DF x - D0))
    have hcomp := ContinuousLinearMap.opNorm_comp_le A (DF x - D0)
    have hM := hMod x hx
    have hprod := mul_le_mul hGamma hM (norm_nonneg _) hΓ_nn
    linarith only [htri, hOld, hcomp, hprod, hContr]
  have hLip : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
      dist (g x) (g y) ≤ q * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_norm
      (convex_closedBall (0 : E) r) hy hx
  have hδ : dist (g 0) 0 ≤ Γ * Y := by
    rw [dist_eq_norm, sub_zero]
    dsimp only [g]
    rw [zero_sub, norm_neg]
    exact (A.le_opNorm (F 0)).trans (mul_le_mul hGamma hRes (norm_nonneg _) hΓ_nn)
  obtain ⟨x, ⟨hx_mem, hx_fix⟩, hx_uniq⟩ :=
    existsUnique_closedBall_fixedPoint g 0 r (Γ * Y) q hr.le hq0 hq1 hδ hLip hBall
  have hfix_iff : ∀ y : E, g y = y ↔ F y = 0 := by
    intro y
    constructor
    · intro hy
      have hAy : A (F y) = 0 := sub_eq_self.mp hy
      exact hA_inj (hAy.trans (map_zero A).symm)
    · intro hy
      dsimp only [g]; rw [hy, map_zero, sub_zero]
  refine ⟨x, ⟨hx_mem, (hfix_iff x).mp hx_fix⟩, ?_⟩
  intro y ⟨hy_mem, hy_zero⟩
  exact hx_uniq y ⟨hy_mem, (hfix_iff y).mpr hy_zero⟩

/-! ### Exact `m = 4` (`b = 1/2`, `C_* = 330`) Single-Center Scalar & Existence Closure -/

theorem m4_single_center_scalar_closure
    {aS S_norm ZT Y4 : ℝ}
    (haS : 114070943207480013 / 1000000000000000000 ≤ aS)
    (hS_cap : S_norm ≤ 4140887127356031 / 1000000000000000)
    (hZT_cap : ZT ≤ 709169545452076 / 1000000000000000)
    (hY4_nn : 0 ≤ Y4)
    (hY4_cap : Y4 ≤ 1535434533328492 / 10000000000000000000000000) :
    S_norm / aS < 36300980872 / 1000000000 ∧
    ZT + (36300980872 / 1000000000 : ℝ) * ((1 / 2) * Real.pi * Y4) < 70916955421 / 100000000000 ∧
    (70916955421 / 100000000000 : ℝ) +
      (36300980872 / 1000000000) * (330 * radius34 * (1 - Real.log radius34)) < 72967588 / 100000000 ∧
    (36300980872 / 1000000000 : ℝ) * Y4 + (72967588 / 100000000) * radius34 < radius34 ∧
    110 * radius34 * (1 - Real.log radius34) < aS := by
  have haS_pos : 0 < aS := lt_of_lt_of_le (by norm_num) haS
  have hGamma : S_norm / aS < 36300980872 / 1000000000 := by
    rw [div_lt_iff₀ haS_pos]
    have h1 : (4140887127356031 / 1000000000000000 : ℝ) <
        (36300980872 / 1000000000) * (114070943207480013 / 1000000000000000000) := by norm_num
    have h2 := mul_le_mul_of_nonneg_left haS (by norm_num : (0 : ℝ) ≤ 36300980872 / 1000000000)
    linarith
  have hpi : Real.pi < 3141592653589793239 / 1000000000000000000 := by linarith [Real.pi_lt_d20]
  have hZ0 : ZT + (36300980872 / 1000000000 : ℝ) * ((1 / 2) * Real.pi * Y4) < 70916955421 / 100000000000 := by
    have h1 : (1 / 2 : ℝ) * Real.pi * Y4 ≤
        (1 / 2) * (3141592653589793239 / 1000000000000000000) * (1535434533328492 / 10000000000000000000000000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi.le (by norm_num)) hY4_cap hY4_nn (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 36300980872 / 1000000000)
    have h3 : (709169545452076 / 1000000000000000 : ℝ) +
        (36300980872 / 1000000000) * ((1 / 2) * (3141592653589793239 / 1000000000000000000) *
          (1535434533328492 / 10000000000000000000000000)) < 70916955421 / 100000000000 := by norm_num
    linarith
  have hlog := radius34_log_upper
  have hq : (70916955421 / 100000000000 : ℝ) +
      (36300980872 / 1000000000) * (330 * radius34 * (1 - Real.log radius34)) < 72967588 / 100000000 := by
    have h1 := mul_lt_mul_of_pos_left hlog (by norm_num [radius34] : (0 : ℝ) < (36300980872 / 1000000000) * (330 * radius34))
    have h2 : (70916955421 / 100000000000 : ℝ) +
        (36300980872 / 1000000000) * (330 * radius34) * (17118095651 / 1000000000) < 72967588 / 100000000 := by
      norm_num [radius34]
    linarith
  have hball : (36300980872 / 1000000000 : ℝ) * Y4 + (72967588 / 100000000) * radius34 < radius34 := by
    have h1 := mul_le_mul_of_nonneg_left hY4_cap (by norm_num : (0 : ℝ) ≤ 36300980872 / 1000000000)
    have h2 : (36300980872 / 1000000000 : ℝ) * (1535434533328492 / 10000000000000000000000000) +
        (72967588 / 100000000) * radius34 < radius34 := by norm_num [radius34]
    linarith
  have htrans : 110 * radius34 * (1 - Real.log radius34) < aS := by
    have h1 := mul_lt_mul_of_pos_left hlog (by norm_num [radius34] : (0 : ℝ) < 110 * radius34)
    have h2 : 110 * radius34 * (17118095651 / 1000000000 : ℝ) < 114070943207480013 / 1000000000000000000 := by
      norm_num [radius34]
    linarith
  exact ⟨hGamma, hZ0, hq, hball, htrans⟩

theorem m4_single_center_newton_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E))
    (D_op D_inv S_op S_inv P_N T M_res : E →L[ℝ] E)
    {aS S_norm ZT Y4 : ℝ}
    (hD_left : D_inv.comp D_op = ContinuousLinearMap.id ℝ E)
    (hD_right : D_op.comp D_inv = ContinuousLinearMap.id ℝ E)
    (hS_left : S_inv.comp S_op = ContinuousLinearMap.id ℝ E)
    (hS_right : S_op.comp S_inv = ContinuousLinearMap.id ℝ E)
    (hS_def : S_op = ContinuousLinearMap.id ℝ E + P_N.comp T)
    (hF_deriv : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      HasFDerivWithinAt F (DF x) (Metric.closedBall (0 : E) radius34) x)
    (haS : 114070943207480013 / 1000000000000000000 ≤ aS)
    (hDinv : ‖D_inv‖ ≤ 1 / aS)
    (hSinv : ‖S_inv‖ ≤ S_norm)
    (hS_cap : S_norm ≤ 4140887127356031 / 1000000000000000)
    (hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ E - P_N).comp T)‖ ≤ ZT)
    (hZT_cap : ZT ≤ 709169545452076 / 1000000000000000)
    (hY4_nn : 0 ≤ Y4)
    (hY4_cap : Y4 ≤ 1535434533328492 / 10000000000000000000000000)
    (hMres : ‖M_res‖ ≤ (1 / 2) * Real.pi * Y4)
    (hRes : ‖F 0‖ ≤ Y4)
    (hMod : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      ‖DF x - (D_op.comp (ContinuousLinearMap.id ℝ E + T) - M_res)‖ ≤
        330 * radius34 * (1 - Real.log radius34)) :
    ∃! x : E, x ∈ Metric.closedBall (0 : E) radius34 ∧ F x = 0 := by
  obtain ⟨hGamma_sc, hZ0_sc, hq_sc, hball_sc, _⟩ :=
    m4_single_center_scalar_closure haS hS_cap hZT_cap hY4_nn hY4_cap
  have hGamma : ‖S_inv.comp D_inv‖ ≤ 36300980872 / 1000000000 := by
    have h1 := ContinuousLinearMap.opNorm_comp_le S_inv D_inv
    have h2 := mul_le_mul hSinv hDinv (norm_nonneg _) (le_trans (norm_nonneg _) hSinv)
    have h3 : S_norm * (1 / aS) = S_norm / aS := by ring
    linarith
  have hZ0 : ‖S_inv.comp ((ContinuousLinearMap.id ℝ E - P_N).comp T)‖ +
      ‖S_inv.comp D_inv‖ * ‖M_res‖ ≤ 70916955421 / 100000000000 := by
    have h1 := mul_le_mul hGamma hMres (norm_nonneg _) (by norm_num)
    linarith
  exact single_center_newton_woodbury_exists F DF D_op D_inv S_op S_inv P_N T M_res
    (by norm_num [radius34]) (by norm_num) hY4_nn (by norm_num) (by norm_num)
    hD_left hD_right hS_left hS_right hS_def hF_deriv hGamma hZ0 hRes hMod hq_sc.le hball_sc.le

/-! ### Exact `m = 3` (`b = 2/3`, `C_* = 700`) Single-Center Scalar & Existence Closure -/

theorem m3_single_center_scalar_closure
    {aS S_norm ZT Y3 : ℝ}
    (haS : 88318467489443719 / 1000000000000000000 ≤ aS)
    (hS_cap : S_norm ≤ 4632700229122317 / 1000000000000000)
    (hZT_cap : ZT ≤ 766107133770391 / 1000000000000000)
    (hY3_nn : 0 ≤ Y3)
    (hY3_cap : Y3 ≤ 1868943375399137 / 10000000000000000000000000) :
    S_norm / aS < 52454490673 / 1000000000 ∧
    ZT + (52454490673 / 1000000000 : ℝ) * ((2 / 3) * Real.pi * Y3) < 76610715431 / 100000000000 ∧
    (76610715431 / 100000000000 : ℝ) +
      (52454490673 / 1000000000) * (700 * radius34 * (1 - Real.log radius34)) < 82896163 / 100000000 ∧
    (52454490673 / 1000000000 : ℝ) * Y3 + (82896163 / 100000000) * radius34 < radius34 ∧
    110 * radius34 * (1 - Real.log radius34) < aS := by
  have haS_pos : 0 < aS := lt_of_lt_of_le (by norm_num) haS
  have hGamma : S_norm / aS < 52454490673 / 1000000000 := by
    rw [div_lt_iff₀ haS_pos]
    have h1 : (4632700229122317 / 1000000000000000 : ℝ) <
        (52454490673 / 1000000000) * (88318467489443719 / 1000000000000000000) := by norm_num
    have h2 := mul_le_mul_of_nonneg_left haS (by norm_num : (0 : ℝ) ≤ 52454490673 / 1000000000)
    linarith
  have hpi : Real.pi < 3141592653589793239 / 1000000000000000000 := by linarith [Real.pi_lt_d20]
  have hZ0 : ZT + (52454490673 / 1000000000 : ℝ) * ((2 / 3) * Real.pi * Y3) < 76610715431 / 100000000000 := by
    have h1 : (2 / 3 : ℝ) * Real.pi * Y3 ≤
        (2 / 3) * (3141592653589793239 / 1000000000000000000) * (1868943375399137 / 10000000000000000000000000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi.le (by norm_num)) hY3_cap hY3_nn (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 52454490673 / 1000000000)
    have h3 : (766107133770391 / 1000000000000000 : ℝ) +
        (52454490673 / 1000000000) * ((2 / 3) * (3141592653589793239 / 1000000000000000000) *
          (1868943375399137 / 10000000000000000000000000)) < 76610715431 / 100000000000 := by norm_num
    linarith
  have hlog := radius34_log_upper
  have hq : (76610715431 / 100000000000 : ℝ) +
      (52454490673 / 1000000000) * (700 * radius34 * (1 - Real.log radius34)) < 82896163 / 100000000 := by
    have h1 := mul_lt_mul_of_pos_left hlog (by norm_num [radius34] : (0 : ℝ) < (52454490673 / 1000000000) * (700 * radius34))
    have h2 : (76610715431 / 100000000000 : ℝ) +
        (52454490673 / 1000000000) * (700 * radius34) * (17118095651 / 1000000000) < 82896163 / 100000000 := by
      norm_num [radius34]
    linarith
  have hball : (52454490673 / 1000000000 : ℝ) * Y3 + (82896163 / 100000000) * radius34 < radius34 := by
    have h1 := mul_le_mul_of_nonneg_left hY3_cap (by norm_num : (0 : ℝ) ≤ 52454490673 / 1000000000)
    have h2 : (52454490673 / 1000000000 : ℝ) * (1868943375399137 / 10000000000000000000000000) +
        (82896163 / 100000000) * radius34 < radius34 := by norm_num [radius34]
    linarith
  have htrans : 110 * radius34 * (1 - Real.log radius34) < aS := by
    have h1 := mul_lt_mul_of_pos_left hlog (by norm_num [radius34] : (0 : ℝ) < 110 * radius34)
    have h2 : 110 * radius34 * (17118095651 / 1000000000 : ℝ) < 88318467489443719 / 1000000000000000000 := by
      norm_num [radius34]
    linarith
  exact ⟨hGamma, hZ0, hq, hball, htrans⟩

theorem m3_single_center_newton_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E))
    (D_op D_inv S_op S_inv P_N T M_res : E →L[ℝ] E)
    {aS S_norm ZT Y3 : ℝ}
    (hD_left : D_inv.comp D_op = ContinuousLinearMap.id ℝ E)
    (hD_right : D_op.comp D_inv = ContinuousLinearMap.id ℝ E)
    (hS_left : S_inv.comp S_op = ContinuousLinearMap.id ℝ E)
    (hS_right : S_op.comp S_inv = ContinuousLinearMap.id ℝ E)
    (hS_def : S_op = ContinuousLinearMap.id ℝ E + P_N.comp T)
    (hF_deriv : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      HasFDerivWithinAt F (DF x) (Metric.closedBall (0 : E) radius34) x)
    (haS : 88318467489443719 / 1000000000000000000 ≤ aS)
    (hDinv : ‖D_inv‖ ≤ 1 / aS)
    (hSinv : ‖S_inv‖ ≤ S_norm)
    (hS_cap : S_norm ≤ 4632700229122317 / 1000000000000000)
    (hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ E - P_N).comp T)‖ ≤ ZT)
    (hZT_cap : ZT ≤ 766107133770391 / 1000000000000000)
    (hY3_nn : 0 ≤ Y3)
    (hY3_cap : Y3 ≤ 1868943375399137 / 10000000000000000000000000)
    (hMres : ‖M_res‖ ≤ (2 / 3) * Real.pi * Y3)
    (hRes : ‖F 0‖ ≤ Y3)
    (hMod : ∀ x ∈ Metric.closedBall (0 : E) radius34,
      ‖DF x - (D_op.comp (ContinuousLinearMap.id ℝ E + T) - M_res)‖ ≤
        700 * radius34 * (1 - Real.log radius34)) :
    ∃! x : E, x ∈ Metric.closedBall (0 : E) radius34 ∧ F x = 0 := by
  obtain ⟨hGamma_sc, hZ0_sc, hq_sc, hball_sc, _⟩ :=
    m3_single_center_scalar_closure haS hS_cap hZT_cap hY3_nn hY3_cap
  have hGamma : ‖S_inv.comp D_inv‖ ≤ 52454490673 / 1000000000 := by
    have h1 := ContinuousLinearMap.opNorm_comp_le S_inv D_inv
    have h2 := mul_le_mul hSinv hDinv (norm_nonneg _) (le_trans (norm_nonneg _) hSinv)
    have h3 : S_norm * (1 / aS) = S_norm / aS := by ring
    linarith
  have hZ0 : ‖S_inv.comp ((ContinuousLinearMap.id ℝ E - P_N).comp T)‖ +
      ‖S_inv.comp D_inv‖ * ‖M_res‖ ≤ 76610715431 / 100000000000 := by
    have h1 := mul_le_mul hGamma hMres (norm_nonneg _) (by norm_num)
    linarith
  exact single_center_newton_woodbury_exists F DF D_op D_inv S_op S_inv P_N T M_res
    (by norm_num [radius34]) (by norm_num) hY3_nn (by norm_num) (by norm_num)
    hD_left hD_right hS_left hS_right hS_def hF_deriv hGamma hZ0 hRes hMod hq_sc.le hball_sc.le

#print axioms radius34_log_upper
#print axioms single_center_newton_woodbury_exists
#print axioms m4_single_center_scalar_closure
#print axioms m4_single_center_newton_exists
#print axioms m3_single_center_scalar_closure
#print axioms m3_single_center_newton_exists
end VortexM2
