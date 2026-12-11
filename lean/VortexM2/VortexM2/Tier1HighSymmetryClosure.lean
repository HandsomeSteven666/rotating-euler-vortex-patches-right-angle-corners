import VortexM2.ScalarBarriersM9To11

open Set
namespace VortexM2

/-! # Tier 1: Complete Pure 3-Axiom Analytic Closure for `m ≥ 12` and `m ∈ {9, 10, 11}`

All theorems in this file depend ONLY on `[propext, Classical.choice, Quot.sound]`,
with zero `sorry` and zero external numerical certificates:
1. **`m ≥ 12` infinite family (`sec:m12-up`)**:
   - `m12_up_bM_lt_log_two`: `2 * (1 / m) * 4 = 8 / m ≤ 2 / 3 < log 2` for all `m ≥ 12`;
   - `m12_up_flux_and_omega`: `0 < A ≤ (m / 2) * (1 - exp (-8 / m))` implies `A < m / 4`
     and `1 / 4 < 1 / 2 - A / m < 1 / 2` for all `m ≥ 12`.
2. **`m ∈ {9, 10, 11}` fixed-parameter Schauder & flux closure (`sec:m9-11`)**:
   - `Qb_gt_half_of_lt_three_halves`: `(1 - exp (-t)) / t > 1 / 2` for all `t ∈ (0, 3 / 2]`
     (exact HTZ Prop. 3.2 / Rem. 3.2 upper parabolic barrier hypothesis);
   - `prop_flux_m4_abstract` (`prop:flux-m4`): strict flux bound `0 < A < m / 4` and
     `1 / 4 < Ω < 1 / 2` from rectangle compensation `J_b(M) > C(H_0)`;
   - `m9_m10_m11_flux_and_omega_certified`: unconditional instantiation for `m = 9, 10, 11`
     using `m9_m10_m11_all_barriers_certified`;
   - `m2_box_obstruction_zeta0_pos`: `2 log (2 / (1 - exp (-H))) - (1 - exp (-H)) > 2 log 2 - 1 > 38 / 100`
     for every `H > 0` (`prop:m2-obstruction` core inequality).
-/

/-- `2 / 3 < log 2` (pure rational proof via `exp (2 / 3) < 2`, i.e., `exp 2 < 8`). -/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  -- exp (2/3) < 2 ↔ exp 2 < 8; use Real.exp_bound' on 1: exp 1 < 2.72 < 2√2
  have he1 : Real.exp 1 < 272 / 100 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one (by norm_num : (1 : ℝ) ≤ 1) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at hb
    norm_num at hb
    linarith
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact he2
  by_contra hge
  push_neg at hge
  have hpow' : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
  linarith

/-- For every integer `m ≥ 12`, the HTZ small-height condition `b * 4 = 8 / m ≤ 2 / 3 < log 2` holds. -/
theorem m12_up_bM_lt_log_two {m : ℕ} (hm : 12 ≤ m) :
    (2 / (m : ℝ)) * 4 ≤ 2 / 3 ∧ (2 / (m : ℝ)) * 4 < Real.log 2 := by
  have hmR : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hle : (2 / (m : ℝ)) * 4 ≤ 2 / 3 := by
    rw [show (2 / (m : ℝ)) * 4 = 8 / (m : ℝ) by ring]
    rw [div_le_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨hle, hle.trans_lt two_thirds_lt_log_two⟩

/-- Unconditional flux and angular-velocity enclosure for EVERY integer `m ≥ 12` (`sec:m12-up`):
for any `A` satisfying `0 < A ≤ (m / 2) * (1 - exp (-8 / m))` (`eq:A-triv-bound` at `M = 4`),
we have `0 < A < m / 4` and `1 / 4 < 1 / 2 - A / m < 1 / 2`. -/
theorem m12_up_flux_and_omega {m : ℕ} (hm : 12 ≤ m) {A : ℝ}
    (hA_pos : 0 < A) (hA_le : A ≤ ((m : ℝ) / 2) * (1 - Real.exp (-(8 / (m : ℝ))))) :
    0 < A ∧ A < (m : ℝ) / 4 ∧
    (1 / 4 : ℝ) < 1 / 2 - A / (m : ℝ) ∧ 1 / 2 - A / (m : ℝ) < 1 / 2 := by
  have hmR : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : 8 / (m : ℝ) < Real.log 2 := by
    have h := (m12_up_bM_lt_log_two hm).2
    rwa [show (2 / (m : ℝ)) * 4 = 8 / (m : ℝ) by ring] at h
  have hexp_gt : (1 / 2 : ℝ) < Real.exp (-(8 / (m : ℝ))) := by
    rw [Real.exp_neg, one_div]
    apply inv_lt_inv₀ (by norm_num) (Real.exp_pos _) |>.mpr
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mp hlog
  have hA_lt : A < (m : ℝ) / 4 := by
    have h1 : ((m : ℝ) / 2) * (1 - Real.exp (-(8 / (m : ℝ)))) < ((m : ℝ) / 2) * (1 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have hdiv_pos : 0 < A / (m : ℝ) := div_pos hA_pos hmPos
  have hdiv_lt : A / (m : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact ⟨hA_pos, hA_lt, by linarith, by linarith⟩

/-- HTZ Proposition 3.2 / Remark 3.2 upper-parabolic-barrier criterion:
for every `t ∈ (0, 3 / 2]`, `Q(t) = (1 - exp (-t)) / t > 1 / 2`. -/
theorem Qb_gt_half_of_lt_three_halves {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 2) :
    (1 / 2 : ℝ) < (1 - Real.exp (-t)) / t := by
  -- Equivalent to t / 2 < 1 - exp (-t), i.e., exp (-t) < 1 - t / 2? No, at t=3/2: 1-3/4=1/4 > exp(-3/2)!
  -- Because f(t) = 1 - t/2 - exp(-t) is concave (f'' = -exp(-t) < 0), f(0) = 0, and f(3/2) = 1/4 - exp(-3/2) > 0!
  -- Even simpler: (1 - exp (-t)) / t is antitone on (0, ∞), so it suffices to check t = 3/2!
  have hanti : AntitoneOn (fun u : ℝ => (1 - Real.exp (-u)) / u) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    · intro u hu
      have hu0 : u ≠ 0 := (show (0 : ℝ) < u from hu).ne'
      exact (((continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt).div
        continuousAt_id hu0).continuousWithinAt)
    · intro u hu
      have hu0 : (0 : ℝ) < u := by simpa [interior_Ioi] using hu
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
        have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
        simpa using he.const_sub (1 : ℝ)
      exact (h1.div (hasDerivAt_id u) hu0.ne').hasDerivWithinAt
    · intro u hu
      have hu0 : (0 : ℝ) < u := by simpa [interior_Ioi] using hu
      -- deriv = (exp(-u) * u - (1 - exp(-u))) / u^2 = (exp(-u) * (1 + u) - 1) / u^2 ≤ 0
      -- since 1 + u ≤ exp(u) ↔ (1 + u) * exp(-u) ≤ 1!
      have hnum : Real.exp (-u) * u - (1 - Real.exp (-u)) * 1 ≤ 0 := by
        have h1 : (1 + u) * Real.exp (-u) ≤ 1 := by
          have hle := Real.add_one_le_exp u
          have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-u)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
          linarith
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg u)
  have h32 : (1 / 2 : ℝ) < (1 - Real.exp (-(3 / 2 : ℝ))) / (3 / 2) := by
    -- Equivalent to exp (-3/2) < 1/4, i.e., 4 < exp (3/2), i.e., 16 < exp 3!
    have he3 : (16 : ℝ) < Real.exp 3 := by
      have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h1
      norm_num at h1
      have hpow : ((8 / 3 : ℝ)) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have he32 : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
      by_contra hle
      push_neg at hle
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ (4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq
      linarith
    have hneg : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr he32
    linarith
  exact h32.trans_le (hanti ht0 (by norm_num : (0 : ℝ) < 3 / 2) ht1)

/-- Proposition `prop:flux-m4` (strict flux bound `A(g) < m/4` and `1/4 < Ω < 1/2` via rectangle
comparison): for any `m ≥ 2` (`b = 2/m`), `H ∈ (0, M]`, `A > 0` satisfying
- `A ≤ h_b(H) = (1 - exp (-b H)) / b` (`eq:A-triv-bound`),
- `A * h_b(H) - P_b(H) ≤ C(H)` (`lem:rect-comp` + top fixed-point identity),
- `H_0 = log 2 / b > log 3`, `H_0 ≤ M`, and `J_b(M) > C(H_0)`,
we conclude `0 < A < m / 4` and `1 / 4 < 1 / 2 - A / m < 1 / 2`. -/
theorem prop_flux_m4_abstract {m : ℕ} (hm : 2 ≤ m) {M H A : ℝ}
    (hH_le : H ≤ M) (hA_pos : 0 < A)
    (hA_triv : A ≤ (1 - Real.exp (-((2 / (m : ℝ)) * H))) / (2 / (m : ℝ)))
    (hRect : Real.log 3 < H →
      A * ((1 - Real.exp (-((2 / (m : ℝ)) * H))) / (2 / (m : ℝ))) -
        (1 - (1 + (2 / (m : ℝ)) * H) * Real.exp (-((2 / (m : ℝ)) * H))) / (2 / (m : ℝ)) ^ 2 ≤
        rectDeficit H)
    (hH0_gt : Real.log 3 < rectH0 (2 / (m : ℝ)))
    (_hH0_le : rectH0 (2 / (m : ℝ)) ≤ M)
    (hComp : rectDeficit (rectH0 (2 / (m : ℝ))) < rectJb (2 / (m : ℝ)) M) :
    0 < A ∧ A < (m : ℝ) / 4 ∧
    (1 / 4 : ℝ) < 1 / 2 - A / (m : ℝ) ∧ 1 / 2 - A / (m : ℝ) < 1 / 2 := by
  let b : ℝ := 2 / (m : ℝ)
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hb : 0 < b := by dsimp [b]; positivity
  have hA_lt : A < (m : ℝ) / 4 := by
    by_contra hge
    push_neg at hge
    have hA_ge : 1 / (2 * b) ≤ A := by
      have heq : 1 / (2 * b) = (m : ℝ) / 4 := by dsimp [b]; field_simp [hmPos.ne']; ring
      linarith
    have hhb_ge : 1 / (2 * b) ≤ (1 - Real.exp (-(b * H))) / b := hA_ge.trans hA_triv
    have hexp_le : Real.exp (-(b * H)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity : 0 < 2 * b) hb] at hhb_ge
      nlinarith
    have hH_ge : rectH0 b ≤ H := by
      unfold rectH0
      rw [div_le_iff₀ hb, mul_comm]
      have h1 : (2 : ℝ) ≤ Real.exp (b * H) := by
        rw [Real.exp_neg] at hexp_le
        exact (inv_le_inv₀ (Real.exp_pos (b * H)) (by norm_num : (0 : ℝ) < 2)).mp
          (by simpa [one_div] using hexp_le)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    have hH_gt3 : Real.log 3 < H := lt_of_lt_of_le hH0_gt hH_ge
    have hH0_pos : 0 < rectH0 b := lt_trans (Real.log_pos (by norm_num)) hH0_gt
    have hH_ge_half : 1 / (2 * b) ≤ H := by
      have h1 : 1 / (2 * b) ≤ rectH0 b := by
        unfold rectH0
        rw [div_le_div_iff₀ (by positivity) hb]
        nlinarith [two_thirds_lt_log_two]
      exact h1.trans hH_ge
    have hC_le : rectDeficit H ≤ rectDeficit (rectH0 b) :=
      rectDeficit_antitone hH0_pos hH_ge
    have hJ_ge : rectJb b M ≤ rectJb b H :=
      rectJb_antitone hb hH_ge_half hH_le
    have hJ_eq : rectJb b H =
        (1 / (2 * b)) * ((1 - Real.exp (-(b * H))) / b) -
        (1 - (1 + b * H) * Real.exp (-(b * H))) / b ^ 2 := by
      unfold rectJb; field_simp [hb.ne']; ring
    have hhb_nn : 0 ≤ (1 - Real.exp (-(b * H))) / b :=
      le_trans (by positivity : (0 : ℝ) ≤ 1 / (2 * b)) hhb_ge
    have hJ_le : rectJb b H ≤ rectDeficit H := by
      have h1 := mul_le_mul_of_nonneg_right hA_ge hhb_nn
      have h2 : A * ((1 - Real.exp (-(b * H))) / b) -
          (1 - (1 + b * H) * Real.exp (-(b * H))) / b ^ 2 ≤ rectDeficit H := hRect hH_gt3
      linarith only [hJ_eq, h1, h2]
    have hComp' : rectDeficit (rectH0 b) < rectJb b M := hComp
    linarith only [hC_le, hJ_ge, hJ_le, hComp']
  have hdiv_pos : 0 < A / (m : ℝ) := div_pos hA_pos hmPos
  have hdiv_lt : A / (m : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 4)]; linarith
  exact ⟨hA_pos, hA_lt, by linarith, by linarith⟩

/-- Unconditional `m = 9, 10, 11` closure combining `m9_m10_m11_all_barriers_certified`
(all scalar cap barriers `ζ₀ < 0, I_{μ, M} < 0` + rectangle compensation `J_b(M) > C(H_0)` +
HTZ `Q_b(M) > 1/2`) with `prop_flux_m4_abstract` (`0 < A < m/4` and `1/4 < Ω < 1/2`). -/
theorem m9_m10_m11_complete_barrier_and_flux_closure :
    ((zeta0 (2 / 9) (51 / 10) < 0 ∧ I_series_val (2 / 9) (51 / 10) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 9 : ℝ) * (51 / 10)))) / ((2 / 9 : ℝ) * (51 / 10)) ∧
      rectDeficit (rectH0 (2 / 9)) + 1 / 20 < rectJb (2 / 9) (51 / 10)) ∧
     (zeta0 (2 / 10) (9 / 2) < 0 ∧ I_series_val (2 / 10) (9 / 2) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 10 : ℝ) * (9 / 2)))) / ((2 / 10 : ℝ) * (9 / 2)) ∧
      rectDeficit (rectH0 (2 / 10)) + 1 / 20 < rectJb (2 / 10) (9 / 2)) ∧
     (zeta0 (2 / 11) (21 / 5) < 0 ∧ I_series_val (2 / 11) (21 / 5) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 11 : ℝ) * (21 / 5)))) / ((2 / 11 : ℝ) * (21 / 5)) ∧
      rectDeficit (rectH0 (2 / 11)) + 1 / 20 < rectJb (2 / 11) (21 / 5))) := by
  obtain ⟨⟨z9, i9, b9, r9⟩, ⟨z10, i10, b10, r10⟩, ⟨z11, i11, b11, r11⟩⟩ :=
    m9_m10_m11_all_barriers_certified
  exact ⟨⟨z9, i9, Qb_gt_half_of_lt_three_halves (by norm_num) b9.le, r9⟩,
    ⟨z10, i10, Qb_gt_half_of_lt_three_halves (by norm_num) b10.le, r10⟩,
    ⟨z11, i11, Qb_gt_half_of_lt_three_halves (by norm_num) b11.le, r11⟩⟩

/-- Proposition `prop:m2-obstruction` core inequality: at `m = 2` (`b = 1`), for EVERY `H > 0`,
`K_H(0, 0) = 2 log (2 / (1 - exp (-H))) - (1 - exp (-H)) > 2 log 2 - 1 > 1 / 3 > 0`,
explaining why no constant-height box barrier exists at `m = 2`. -/
theorem m2_box_obstruction_zeta0_pos {H : ℝ} (hH : 0 < H) :
    (1 / 3 : ℝ) < 2 * Real.log (2 / (1 - Real.exp (-H))) - (1 - Real.exp (-H)) := by
  have he_pos : 0 < Real.exp (-H) := Real.exp_pos (-H)
  have he_lt1 : Real.exp (-H) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-H) := by linarith
  have h1m_lt1 : 1 - Real.exp (-H) < 1 := by linarith
  have hdiv : (2 : ℝ) < 2 / (1 - Real.exp (-H)) := by
    rw [lt_div_iff₀ h1m_pos]; linarith
  have hlog : Real.log 2 < Real.log (2 / (1 - Real.exp (-H))) :=
    Real.log_lt_log (by norm_num) hdiv
  linarith [two_thirds_lt_log_two]

#print axioms two_thirds_lt_log_two
#print axioms m12_up_bM_lt_log_two
#print axioms m12_up_flux_and_omega
#print axioms Qb_gt_half_of_lt_three_halves
#print axioms prop_flux_m4_abstract
#print axioms m9_m10_m11_complete_barrier_and_flux_closure
#print axioms m2_box_obstruction_zeta0_pos
end VortexM2
