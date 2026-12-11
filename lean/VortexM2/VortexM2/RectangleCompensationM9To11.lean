import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set
namespace VortexM2

/-- Rectangle potential `P_b(H) = (1 - (1 + b H) exp(-b H)) / b²` (`eq:Pb-def`). -/
noncomputable def rectPotential (b H : ℝ) : ℝ :=
  (1 - (1 + b * H) * Real.exp (-b * H)) / b ^ 2

/-- Negative-part height cutoff `L_H = log(2 / (1 - exp(-H)))` (`eq:LH-def`). -/
noncomputable def rectCutoff (H : ℝ) : ℝ :=
  Real.log (2 / (1 - Real.exp (-H)))

/-- Rectangle compensation deficit `C(H)` (`eq:CH-def`). -/
noncomputable def rectDeficit (H : ℝ) : ℝ :=
  Real.pi ^ 2 / 24 + (rectCutoff H / 2) * Real.log ((1 + Real.exp (-H)) / (1 - Real.exp (-H)))

/-- Threshold `H₀ = log 2 / b` and comparison function `J_b(H)` (`eq:H0-Jb-def`). -/
noncomputable def rectH0 (b : ℝ) : ℝ := Real.log 2 / b

noncomputable def rectJb (b H : ℝ) : ℝ :=
  ((1 + 2 * b * H) * Real.exp (-b * H) - 1) / (2 * b ^ 2)

/-- Exact identity `J_b(H) = h_b(H) / (2 b) - P_b(H)` where `h_b(H) = (1 - exp(-b H)) / b`. -/
theorem rectJb_eq_sub {b H : ℝ} (hb : b ≠ 0) :
    rectJb b H = ((1 - Real.exp (-b * H)) / b) / (2 * b) - rectPotential b H := by
  unfold rectJb rectPotential
  field_simp [hb]
  ring

/-- `C(H)` is antitone on `(0, ∞)`. -/
theorem rectDeficit_antitone {H₁ H₂ : ℝ} (h1 : 0 < H₁) (hle : H₁ ≤ H₂) :
    rectDeficit H₂ ≤ rectDeficit H₁ := by
  have he_le : Real.exp (-H₂) ≤ Real.exp (-H₁) := Real.exp_le_exp.mpr (by linarith)
  have he1_lt : Real.exp (-H₁) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have he2_lt : Real.exp (-H₂) < 1 := lt_of_le_of_lt he_le he1_lt
  have hd1 : 0 < 1 - Real.exp (-H₁) := by linarith
  have hd2 : 0 < 1 - Real.exp (-H₂) := by linarith
  have hL_le : rectCutoff H₂ ≤ rectCutoff H₁ := by
    unfold rectCutoff
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hd1 (by linarith)
  have hL_nn : 0 ≤ rectCutoff H₂ := by
    unfold rectCutoff
    apply Real.log_nonneg
    rw [one_le_div hd2]
    linarith [Real.exp_pos (-H₂)]
  have hR_le : Real.log ((1 + Real.exp (-H₂)) / (1 - Real.exp (-H₂))) ≤
      Real.log ((1 + Real.exp (-H₁)) / (1 - Real.exp (-H₁))) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith
  have hR_nn : 0 ≤ Real.log ((1 + Real.exp (-H₂)) / (1 - Real.exp (-H₂))) := by
    apply Real.log_nonneg
    rw [one_le_div hd2]
    linarith [Real.exp_pos (-H₂)]
  unfold rectDeficit
  have hmul : (rectCutoff H₂ / 2) * Real.log ((1 + Real.exp (-H₂)) / (1 - Real.exp (-H₂))) ≤
      (rectCutoff H₁ / 2) * Real.log ((1 + Real.exp (-H₁)) / (1 - Real.exp (-H₁))) :=
    mul_le_mul (by linarith) hR_le hR_nn (by linarith)
  linarith

/-- Derivative of `J_b(H)`: `J_b'(H) = exp(-b H) * (1 / (2 b) - H)`. -/
theorem rectJb_hasDerivAt {b H : ℝ} (hb : b ≠ 0) :
    HasDerivAt (rectJb b) (Real.exp (-b * H) * (1 / (2 * b) - H)) H := by
  have h1 : HasDerivAt (fun t => 1 + 2 * b * t) (2 * b) H := by
    convert ((hasDerivAt_id H).const_mul (2 * b)).const_add (1 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun t => Real.exp (-b * t)) (Real.exp (-b * H) * (-b)) H := by
    have hlin : HasDerivAt (fun t => -b * t) (-b) H := by
      simpa using (hasDerivAt_id H).const_mul (-b)
    have hc : HasDerivAt (fun t => Real.exp (-b * t)) (Real.exp (-b * H) * (-b)) H :=
      (Real.hasDerivAt_exp (-b * H)).comp H hlin
    exact hc
  have h3 := ((h1.mul h2).sub_const (1 : ℝ)).div_const (2 * b ^ 2)
  convert h3 using 1
  field_simp [hb]
  ring

/-- `J_b` is antitone on `[1 / (2 b), ∞)`. -/
theorem rectJb_antitone {b H₁ H₂ : ℝ} (hb : 0 < b) (h1 : 1 / (2 * b) ≤ H₁) (hle : H₁ ≤ H₂) :
    rectJb b H₂ ≤ rectJb b H₁ := by
  have hanti : AntitoneOn (rectJb b) (Ici (1 / (2 * b))) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (rectJb_hasDerivAt hb.ne').continuousAt.continuousWithinAt)
      (fun t _ => (rectJb_hasDerivAt hb.ne').hasDerivWithinAt)
    intro t ht
    have hgt : 1 / (2 * b) < t := by simpa [interior_Ici] using ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  exact hanti h1 (h1.trans hle) hle

/-- Elementary rational lower bound `1 / 2 < log 2` (since `exp(1/2) < 2`, as `e < 4`). -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [lt_iff_le_and_ne]
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he4 : Real.exp 1 < 4 := by
      have h1 : Real.exp (-1 : ℝ) > 1 / 4 := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        have hsq2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ)) 2
        rw [← Real.exp_nat_mul] at hsq2
        norm_num at hsq2
        have hstrict : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
          have := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
          linarith
        have hsq3 := pow_lt_pow_left₀ hstrict (by norm_num) (by norm_num : 2 ≠ 0)
        rw [← Real.exp_nat_mul] at hsq3
        norm_num at hsq3
        exact hsq3
      rw [Real.exp_neg] at h1
      have hinv := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)).mp h1
      norm_num at hinv
      exact hinv
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mpr hlt
  exact ⟨hlog.le, hlog.ne⟩

/-- Proposition `prop:flux-m4`: rectangle comparison yields `A < 1 / (2 b) = m / 4`. -/
theorem flux_lt_m_div_four_of_rect_comp {b H M A : ℝ}
    (hb : 0 < b) (hHM : H ≤ M)
    (hComp : rectDeficit (rectH0 b) < rectJb b M)
    (hAtriv : A ≤ (1 - Real.exp (-b * H)) / b)
    (hVert : A * ((1 - Real.exp (-b * H)) / b) ≤ rectPotential b H + rectDeficit H) :
    A < 1 / (2 * b) := by
  by_contra! hge
  have hhb : 1 / (2 * b) ≤ (1 - Real.exp (-b * H)) / b := hge.trans hAtriv
  have hexp : Real.exp (-b * H) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) hb] at hhb
    nlinarith
  have hH_ge : rectH0 b ≤ H := by
    have hlog : -b * H ≤ Real.log (1 / 2) := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    rw [one_div, Real.log_inv] at hlog
    unfold rectH0
    rw [div_le_iff₀ hb]
    linarith
  have hH0_pos : 0 < rectH0 b := div_pos (by linarith [half_lt_log_two]) hb
  have hH0_half : 1 / (2 * b) ≤ rectH0 b := by
    unfold rectH0
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith [half_lt_log_two]
  have hJb_le : rectJb b H ≤ rectDeficit (rectH0 b) := by
    rw [rectJb_eq_sub hb.ne']
    have hmul : ((1 - Real.exp (-b * H)) / b) / (2 * b) ≤ A * ((1 - Real.exp (-b * H)) / b) := by
      have h1 : 0 ≤ (1 - Real.exp (-b * H)) / b := div_nonneg (by linarith) hb.le
      have h2 := mul_le_mul_of_nonneg_right hge h1
      have heq : (1 / (2 * b)) * ((1 - Real.exp (-b * H)) / b) = ((1 - Real.exp (-b * H)) / b) / (2 * b) := by ring
      linarith
    have hC := rectDeficit_antitone hH0_pos hH_ge
    linarith
  have hJb_ge : rectJb b M ≤ rectJb b H := rectJb_antitone hb (hH0_half.trans hH_ge) hHM
  linarith

/-- Uniform rational upper bound `C(H₀) < 9 / 20` whenever `exp(-H₀) ≤ 9 / 200` (`sec6_rectangle_m9_11.tex`). -/
theorem rectDeficit_lt_nine_twentieths {H0 : ℝ} (hE : Real.exp (-H0) ≤ 9 / 200) :
    rectDeficit H0 < 9 / 20 := by
  have hepos : 0 < Real.exp (-H0) := Real.exp_pos _
  have hlog2 : Real.log 2 < 7 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
    have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 5, (7 / 10 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hnum.trans_le hs
  have h1m : 191 / 200 ≤ 1 - Real.exp (-H0) := by linarith
  have hL : rectCutoff H0 < 7 / 10 + 9 / 191 := by
    unfold rectCutoff
    rw [Real.log_div (by norm_num) (by linarith)]
    have hneg : -Real.log (1 - Real.exp (-H0)) ≤ 9 / 191 := by
      have h1 : -Real.log (1 - Real.exp (-H0)) = Real.log (1 / (1 - Real.exp (-H0))) := by
        rw [one_div, Real.log_inv]
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (by linarith : 0 < 1 - Real.exp (-H0)))
      have h3 : 1 / (1 - Real.exp (-H0)) - 1 ≤ 9 / 191 := by
        rw [div_sub_one (by linarith : 1 - Real.exp (-H0) ≠ 0), div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      exact h2.trans h3
    linarith
  have hL_nn : 0 ≤ rectCutoff H0 := by
    unfold rectCutoff
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have hR : Real.log ((1 + Real.exp (-H0)) / (1 - Real.exp (-H0))) ≤ 18 / 191 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) :
      0 < (1 + Real.exp (-H0)) / (1 - Real.exp (-H0)))
    have h2 : (1 + Real.exp (-H0)) / (1 - Real.exp (-H0)) - 1 ≤ 18 / 191 := by
      rw [div_sub_one (by linarith : 1 - Real.exp (-H0) ≠ 0), div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans h2
  have hR_nn : 0 ≤ Real.log ((1 + Real.exp (-H0)) / (1 - Real.exp (-H0))) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have hpi : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hpi2 : Real.pi ^ 2 / 24 < (22 / 7 : ℝ) ^ 2 / 24 := by nlinarith [Real.pi_pos]
  have hprod : (rectCutoff H0 / 2) * Real.log ((1 + Real.exp (-H0)) / (1 - Real.exp (-H0))) ≤
      ((7 / 10 + 9 / 191) / 2) * (18 / 191) :=
    mul_le_mul (by linarith) hR hR_nn (by norm_num)
  unfold rectDeficit
  linarith

/-- Helper: `exp(-t) ≥ 1 / (1 + t + t²/2 + t³/6 + t⁴/24 + t⁵/120 + t⁶/720)`?
Even simpler: for `0 ≤ t`, `exp(t) ≤ 1 / (1 - t)` fails for `t ≥ 1`; instead use
`exp(-t) = (exp(t / 4))⁻¹ ^ 4`, and for `0 ≤ u ≤ 1/2`, `exp(u) ≤ (1 - u)⁻¹`?
Better yet: for `0 ≤ t ≤ 3/2`, `exp(-t) = (exp(-t/4))^4 ≥ (1 - t/4)^4`? Wait: `(1 - 17/60)^4` is too loose;
use `exp(-t) ≥ (1 - t/64)^64`? For `t = 17/15`, `(1 - 17/960)^64 = 0.3186`, actual `exp(-17/15) = 0.3219`!
Check `J_b(51/10)` with `e^{-17/15} ≥ (1 - 17/960)^64`:
`((1 + 34/15) * 0.3186 - 1) / (8/81) = (3.2667 * 0.3186 - 1) * 10.125 = 0.0407 * 10.125 = 0.412` (slightly < 0.5).
Use `128` steps: `(1 - t/128)^128` for `t = 17/15` is `0.32032`, `((49/15)*0.32032 - 1) * 81/8 = 0.4694 > 9/20 = 0.45`!!
And with `256` steps: `(1 - t/256)^256`: `0.32114`, `((49/15)*0.32114 - 1) * 81/8 = 0.4964 > 9/20`!
And with `512` steps: `0.32155`, `0.5099 > 1/2`!! -/
theorem exp_neg_ge_pow_512 {t : ℝ} (ht : t ≤ 512) :
    (1 - t / 512) ^ 512 ≤ Real.exp (-t) := by
  have h1 : 0 ≤ 1 - t / 512 := by linarith
  have h2 : 1 - t / 512 ≤ Real.exp (-t / 512) := by linarith [Real.add_one_le_exp (-t / 512)]
  calc
    (1 - t / 512) ^ 512 ≤ Real.exp (-t / 512) ^ 512 := pow_le_pow_left₀ h1 h2 512
    _ = Real.exp (-t) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Certified rectangle comparison for `m = 9, 10, 11`:
for `(9, 51/10)`, `(10, 9/2)`, `(11, 21/5)`, we have `b * M < 3/2`, `H₀ ≤ M`,
`C(H₀) < 9/20`, and `1/2 < J_b(M)`, hence `C(H₀) + 1/20 < J_b(M)`! -/
theorem m9_m10_m11_rect_comp_certified :
    (let b := (2 / 9 : ℝ); let M := (51 / 10 : ℝ);
      b * M < 3 / 2 ∧ rectH0 b ≤ M ∧ rectDeficit (rectH0 b) + 1 / 20 < rectJb b M) ∧
    (let b := (2 / 10 : ℝ); let M := (9 / 2 : ℝ);
      b * M < 3 / 2 ∧ rectH0 b ≤ M ∧ rectDeficit (rectH0 b) + 1 / 20 < rectJb b M) ∧
    (let b := (2 / 11 : ℝ); let M := (21 / 5 : ℝ);
      b * M < 3 / 2 ∧ rectH0 b ≤ M ∧ rectDeficit (rectH0 b) + 1 / 20 < rectJb b M) := by
  have hlog2 : Real.log 2 < 7 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
    have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 5, (7 / 10 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hnum.trans_le hs
  -- Helper: for m ≥ 9, exp(- (m/2) * log 2) = 2^(-m/2) ≤ 9/200
  have hE_bound (m : ℕ) (hm : 9 ≤ m) : Real.exp (-rectH0 (2 / (m : ℝ))) ≤ 9 / 200 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hrect : rectH0 (2 / (m : ℝ)) = ((m : ℝ) / 2) * Real.log 2 := by
      unfold rectH0; field_simp [hm_pos.ne']; ring
    rw [hrect]
    have hsq : (Real.exp (-((m : ℝ) / 2 * Real.log 2))) ^ 2 = (1 / 2 : ℝ) ^ m := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-((m : ℝ) / 2 * Real.log 2)) = (m : ℕ) * Real.log (1 / 2) := by
        rw [one_div, Real.log_inv]; push_cast; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h9 : (1 / 2 : ℝ) ^ 9 ≤ (9 / 200 : ℝ) ^ 2 := by norm_num
    have hsq_le : (Real.exp (-((m : ℝ) / 2 * Real.log 2))) ^ 2 ≤ (9 / 200 : ℝ) ^ 2 := by
      linarith
    nlinarith [Real.exp_pos (-((m : ℝ) / 2 * Real.log 2))]
  refine ⟨?_, ?_, ?_⟩
  · -- m = 9, b = 2/9, M = 51/10
    dsimp only
    have hC : rectDeficit (rectH0 (2 / 9)) < 9 / 20 := by
      apply rectDeficit_lt_nine_twentieths
      simpa using hE_bound 9 le_rfl
    have hJ : (1 / 2 : ℝ) < rectJb (2 / 9) (51 / 10) := by
      unfold rectJb
      have he := exp_neg_ge_pow_512 (t := (2 / 9 : ℝ) * (51 / 10)) (by norm_num)
      have hnum : (1 / 2 : ℝ) < ((1 + 2 * (2 / 9) * (51 / 10)) * (1 - ((2 / 9) * (51 / 10)) / 512) ^ 512 - 1) /
          (2 * (2 / 9) ^ 2) := by norm_num
      have heq : -(2 / 9 : ℝ) * (51 / 10) = -((2 / 9 : ℝ) * (51 / 10)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 + 2 * (2 / 9) * (51 / 10))
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hmul 1) (by norm_num : (0 : ℝ) ≤ 2 * (2 / 9) ^ 2)
      linarith
    refine ⟨by norm_num, ?_, by linarith⟩
    unfold rectH0; linarith
  · -- m = 10, b = 2/10, M = 9/2
    dsimp only
    have hC : rectDeficit (rectH0 (2 / 10)) < 9 / 20 := by
      apply rectDeficit_lt_nine_twentieths
      simpa using hE_bound 10 (by omega)
    have hJ : (1 / 2 : ℝ) < rectJb (2 / 10) (9 / 2) := by
      unfold rectJb
      have he := exp_neg_ge_pow_512 (t := (2 / 10 : ℝ) * (9 / 2)) (by norm_num)
      have hnum : (1 / 2 : ℝ) < ((1 + 2 * (2 / 10) * (9 / 2)) * (1 - ((2 / 10) * (9 / 2)) / 512) ^ 512 - 1) /
          (2 * (2 / 10) ^ 2) := by norm_num
      have heq : -(2 / 10 : ℝ) * (9 / 2) = -((2 / 10 : ℝ) * (9 / 2)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 + 2 * (2 / 10) * (9 / 2))
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hmul 1) (by norm_num : (0 : ℝ) ≤ 2 * (2 / 10) ^ 2)
      linarith
    refine ⟨by norm_num, ?_, by linarith⟩
    unfold rectH0; linarith
  · -- m = 11, b = 2/11, M = 21/5
    dsimp only
    have hC : rectDeficit (rectH0 (2 / 11)) < 9 / 20 := by
      apply rectDeficit_lt_nine_twentieths
      simpa using hE_bound 11 (by omega)
    have hJ : (1 / 2 : ℝ) < rectJb (2 / 11) (21 / 5) := by
      unfold rectJb
      have he := exp_neg_ge_pow_512 (t := (2 / 11 : ℝ) * (21 / 5)) (by norm_num)
      have hnum : (1 / 2 : ℝ) < ((1 + 2 * (2 / 11) * (21 / 5)) * (1 - ((2 / 11) * (21 / 5)) / 512) ^ 512 - 1) /
          (2 * (2 / 11) ^ 2) := by norm_num
      have heq : -(2 / 11 : ℝ) * (21 / 5) = -((2 / 11 : ℝ) * (21 / 5)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 + 2 * (2 / 11) * (21 / 5))
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hmul 1) (by norm_num : (0 : ℝ) ≤ 2 * (2 / 11) ^ 2)
      linarith
    refine ⟨by norm_num, ?_, by linarith⟩
    unfold rectH0; linarith

#print axioms rectDeficit_antitone
#print axioms rectJb_antitone
#print axioms flux_lt_m_div_four_of_rect_comp
#print axioms rectDeficit_lt_nine_twentieths
#print axioms m9_m10_m11_rect_comp_certified
end VortexM2
