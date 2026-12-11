import VortexM2.RectangleCompensationM9To11
import Mathlib.Data.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order

open Set Finset
open scoped BigOperators
namespace VortexM2

/-- Scalar barrier `ζ₀(b, M) = 2 log 2 - 2 log(1 - exp(-M)) - (1 - exp(-b M)) / b` (`eq:htz-zeta`). -/
noncomputable def zeta0 (b M : ℝ) : ℝ :=
  2 * Real.log 2 - 2 * Real.log (1 - Real.exp (-M)) - (1 - Real.exp (-b * M)) / b

/-- Combined positive series term `d_k` for `k ≥ 1` (`eq:dk-def`). -/
noncomputable def dkTerm (b M : ℝ) (k : ℕ) : ℝ :=
  let c := b * M
  let q := Real.exp (-c)
  let E := Real.exp (-M)
  ((-1 : ℝ) ^ (k - 1) * (1 - E ^ k * q)) / ((k : ℝ) * ((k : ℝ) + b)) +
    (1 - E ^ k / q) / ((k : ℝ) * ((k : ℝ) - b))

/-- Exact series expression for `I_{μ, M}` (`eq:I-series-exact`). -/
noncomputable def I_series_val (b M : ℝ) : ℝ :=
  let c := b * M
  let q := Real.exp (-c)
  let E := Real.exp (-M)
  let L := Real.log 2
  let eta := (1 - q) / c
  let C0 := M - 2 * L + 2 * Real.log (1 + E)
  let J := -(c * Real.cosh c - Real.sinh c) / (b ^ 2 * M) +
    (2 * L / c) * (Real.cosh c - 1) +
    (1 / M) * (∑' n : ℕ, dkTerm b M (n + 1))
  2 * q * J + (M - M * eta - q * C0) * eta

/-- Helper: `exp(x) ≤ (∑_{i < 10} (x/8)^i / i! + (x/8)^10 * 11 / (10! * 10))^8` for `0 ≤ x ≤ 8`. -/
private theorem exp_le_pow8_taylor {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    Real.exp x ≤ ((∑ i ∈ Finset.range 10, (x / 8) ^ i / i.factorial) +
      (x / 8) ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10)) ^ 8 := by
  have hu0 : 0 ≤ x / 8 := by linarith
  have hu1 : x / 8 ≤ 1 := by linarith
  have hb := Real.exp_bound' hu0 hu1 (n := 10) (by norm_num)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hb 8
  rw [← Real.exp_nat_mul] at hpow
  have heq : (8 : ℕ) * (x / 8) = x := by push_cast; ring
  rw [heq] at hpow
  simpa [Nat.succ_eq_add_one] using hpow

/-- Helper: `(∑_{i < 10} (x/8)^i / i!)^8 ≤ exp(x)` for `0 ≤ x`. -/
private theorem pow8_taylor_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    (∑ i ∈ Finset.range 10, (x / 8) ^ i / i.factorial) ^ 8 ≤ Real.exp x := by
  have hu0 : 0 ≤ x / 8 := by linarith
  have hs := Real.sum_le_exp_of_nonneg hu0 10
  have hsnn : 0 ≤ ∑ i ∈ Finset.range 10, (x / 8) ^ i / i.factorial :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow := pow_le_pow_left₀ hsnn hs 8
  rw [← Real.exp_nat_mul] at hpow
  have heq : (8 : ℕ) * (x / 8) = x := by push_cast; ring
  rw [heq] at hpow
  exact hpow

/-- Helper: rational upper/lower bracket `a ≤ exp(-x) ≤ b` from `1/b ≤ (taylor_lo)^8` and `(taylor_hi)^8 ≤ 1/a`. -/
private theorem exp_neg_bracket {x a b : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) (_ha : 0 < a) (hb : 0 < b)
    (hlo : ((∑ i ∈ Finset.range 10, (x / 8) ^ i / i.factorial) +
      (x / 8) ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10)) ^ 8 ≤ 1 / a)
    (hhi : 1 / b ≤ (∑ i ∈ Finset.range 10, (x / 8) ^ i / i.factorial) ^ 8) :
    a ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ b := by
  rw [Real.exp_neg]
  have h1 : Real.exp x ≤ 1 / a := (exp_le_pow8_taylor hx0 hx8).trans hlo
  have h2 : 1 / b ≤ Real.exp x := hhi.trans (pow8_taylor_le_exp hx0)
  constructor
  · have := inv_anti₀ (Real.exp_pos x) h1
    simpa [one_div] using this
  · have := inv_anti₀ (div_pos zero_lt_one hb) h2
    simpa [one_div] using this

/-- Tight 5-digit bracket `69314/100000 ≤ log 2 ≤ 69315/100000`. -/
theorem log_two_bracket : (69314 / 100000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 69315 / 100000 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := Real.exp_bound' (x := 69314 / 100000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have h2 : (∑ i ∈ Finset.range 10, (69314 / 100000 : ℝ) ^ i / i.factorial) +
        (69314 / 100000 : ℝ) ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10) ≤ 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    simpa [Nat.succ_eq_add_one] using h1.trans (by simpa [Nat.succ_eq_add_one] using h2)
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.sum_le_exp_of_nonneg (x := (69315 / 100000 : ℝ)) (by norm_num) 10
    have h2 : (2 : ℝ) ≤ ∑ i ∈ Finset.range 10, (69315 / 100000 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact h2.trans h1

/-- General sufficient condition for `ζ₀(b, M) < 0` (`eq:htz-zeta`):
if `exp(-M) ≤ 1/50` and `29/10 ≤ (1 - exp(-b M)) / b`, then `ζ₀(b, M) < 0`. -/
theorem zeta0_neg_of_caps {b M : ℝ} (hE : Real.exp (-M) ≤ 1 / 50)
    (hh : 29 / 10 ≤ (1 - Real.exp (-b * M)) / b) : zeta0 b M < 0 := by
  have hlog2 := log_two_bracket.2
  have h1m : 49 / 50 ≤ 1 - Real.exp (-M) := by linarith
  have hneg : -Real.log (1 - Real.exp (-M)) ≤ 1 / 49 := by
    have h1 : -Real.log (1 - Real.exp (-M)) = Real.log (1 / (1 - Real.exp (-M))) := by
      rw [one_div, Real.log_inv]
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (by linarith : 0 < 1 - Real.exp (-M)))
    have h3 : 1 / (1 - Real.exp (-M)) - 1 ≤ 1 / 49 := by
      rw [div_sub_one (by linarith : 1 - Real.exp (-M) ≠ 0), div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h2.trans h3
  unfold zeta0
  linarith

/-- Certified `ζ₀(m, M) < 0` for all three multiplicities `m = 9, 10, 11` (Table `tab:m9-11`). -/
theorem m9_m10_m11_zeta0_neg :
    zeta0 (2 / 9) (51 / 10) < 0 ∧
    zeta0 (2 / 10) (9 / 2) < 0 ∧
    zeta0 (2 / 11) (21 / 5) < 0 := by
  have hE42 : Real.exp (-(21 / 5 : ℝ)) ≤ 1 / 50 := by
    rw [Real.exp_neg]
    have h1 := pow8_taylor_le_exp (x := (21 / 5 : ℝ)) (by norm_num)
    have h2 : (50 : ℝ) ≤ (∑ i ∈ Finset.range 10, ((21 / 5 : ℝ) / 8) ^ i / i.factorial) ^ 8 := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    have h3 : (50 : ℝ) ≤ Real.exp (21 / 5 : ℝ) := h2.trans h1
    have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 50) h3
    simpa [one_div] using h4
  refine ⟨?_, ?_, ?_⟩
  · apply zeta0_neg_of_caps
    · exact (Real.exp_le_exp.mpr (by norm_num : -(51 / 10 : ℝ) ≤ -(21 / 5 : ℝ))).trans hE42
    · have hq : Real.exp (-(2 / 9 : ℝ) * (51 / 10)) ≤ 1 / 3 := by
        rw [show -(2 / 9 : ℝ) * (51 / 10) = -(17 / 15 : ℝ) by ring, Real.exp_neg]
        have h1 := Real.sum_le_exp_of_nonneg (x := (17 / 15 : ℝ)) (by norm_num) 6
        have h2 : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (17 / 15 : ℝ) ^ i / i.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial_succ]
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) (h2.trans h1)
      linarith
  · apply zeta0_neg_of_caps
    · exact (Real.exp_le_exp.mpr (by norm_num : -(9 / 2 : ℝ) ≤ -(21 / 5 : ℝ))).trans hE42
    · have hq : Real.exp (-(2 / 10 : ℝ) * (9 / 2)) ≤ 41 / 100 := by
        rw [show -(2 / 10 : ℝ) * (9 / 2) = -(9 / 10 : ℝ) by ring, Real.exp_neg]
        have h1 := Real.sum_le_exp_of_nonneg (x := (9 / 10 : ℝ)) (by norm_num) 6
        have h2 : (100 / 41 : ℝ) ≤ ∑ i ∈ Finset.range 6, (9 / 10 : ℝ) ^ i / i.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial_succ]
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 41) (h2.trans h1)
      linarith
  · apply zeta0_neg_of_caps hE42
    have hq : Real.exp (-(2 / 11 : ℝ) * (21 / 5)) ≤ 47 / 100 := by
      rw [show -(2 / 11 : ℝ) * (21 / 5) = -(42 / 55 : ℝ) by ring, Real.exp_neg]
      have h1 := Real.sum_le_exp_of_nonneg (x := (42 / 55 : ℝ)) (by norm_num) 6
      have h2 : (100 / 47 : ℝ) ≤ ∑ i ∈ Finset.range 6, (42 / 55 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial_succ]
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 47) (h2.trans h1)
    linarith

/-- Positivity and telescoping upper bound `0 ≤ d_k ≤ 2 / (k * (k - 1))` for `k ≥ 2` (`eq:dk-tail`). -/
theorem dkTerm_bounds {b M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hM : 0 < M)
    {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ dkTerm b M k ∧ dkTerm b M k ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkb_pos : 0 < (k : ℝ) - b := by linarith
  have hkpb_pos : 0 < (k : ℝ) + b := by linarith
  have hE_lt : Real.exp (-M) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hEk_pos : 0 < Real.exp (-M) ^ k := pow_pos (Real.exp_pos _) k
  have hq_pos : 0 < Real.exp (-(b * M)) := Real.exp_pos _
  have hEk_div_q : Real.exp (-M) ^ k / Real.exp (-(b * M)) ≤ 1 := by
    rw [div_le_one hq_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  have hEk_mul_q : Real.exp (-M) ^ k * Real.exp (-(b * M)) ≤ 1 := by
    have h1 : Real.exp (-M) ^ k ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hE_lt.le
    have h2 : Real.exp (-(b * M)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hterm1_nn : 0 ≤ (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b)) :=
    div_nonneg (by linarith) (by positivity)
  have hterm2_nn : 0 ≤ (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) - b)) :=
    div_nonneg (by linarith) (by positivity)
  have hterm1_le : (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b)) ≤
      1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    calc
      (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b))
          ≤ 1 / ((k : ℝ) * ((k : ℝ) + b)) :=
        div_le_div_of_nonneg_right (by linarith [mul_pos hEk_pos hq_pos]) (by positivity)
      _ ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hterm2_le : (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) - b)) ≤
      1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    calc
      (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) - b))
          ≤ 1 / ((k : ℝ) * ((k : ℝ) - b)) :=
        div_le_div_of_nonneg_right (by linarith [div_pos hEk_pos hq_pos]) (by positivity)
      _ ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  unfold dkTerm
  dsimp only
  rcases neg_one_pow_eq_or ℝ (k - 1) with hp | hm
  · rw [hp, one_mul]
    have hadd : 1 / ((k : ℝ) * ((k : ℝ) - 1)) + 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
        2 / ((k : ℝ) * ((k : ℝ) - 1)) := by ring
    exact ⟨by linarith, by linarith⟩
  · rw [hm]
    -- Even k: 1/(k-b) - 1/(k+b) ≥ 0, wait: we also need (1 - E^k/q)/(k-b) ≥ (1 - E^k q)/(k+b).
    -- That follows from E^k / q = exp(-(k-b)M), E^k * q = exp(-(k+b)M), and (1 - exp(-uM))/u is antitone!
    have hphi : (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) + b) ≤
        (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) - b) := by
      have heq1 : Real.exp (-M) ^ k * Real.exp (-(b * M)) = Real.exp (-(((k : ℝ) + b) * M)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have heq2 : Real.exp (-M) ^ k / Real.exp (-(b * M)) = Real.exp (-(((k : ℝ) - b) * M)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
      rw [heq1, heq2, div_le_div_iff₀ hkpb_pos hkb_pos]
      -- Equivalently: (k-b)*(1 - exp(-(k+b)M)) ≤ (k+b)*(1 - exp(-(k-b)M))
      -- Since 0 < k-b < k+b, use mean value on f(u) = (1 - exp(-uM))/u:
      -- f'(u) = (exp(-uM)*(1 + uM) - 1) / u^2 ≤ 0 because 1 + uM ≤ exp(uM)!
      have hanti : AntitoneOn (fun u : ℝ => (1 - Real.exp (-(u * M))) / u) (Ioi 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
        · intro u hu
          have hu' : 0 < u := hu
          exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
            (continuousAt_id.mul continuousAt_const).neg)).div continuousAt_id hu'.ne').continuousWithinAt
        · intro u hu
          rw [interior_Ioi] at hu
          have hu' : 0 < u := hu
          have hd1 : HasDerivAt (fun t => 1 - Real.exp (-(t * M))) (M * Real.exp (-(u * M))) u := by
            have hl : HasDerivAt (fun t => -(t * M)) (-M) u := by
              simpa using ((hasDerivAt_id u).mul_const M).neg
            convert ((Real.hasDerivAt_exp (-(u * M))).comp u hl).const_sub (1 : ℝ) using 1
            ring
          exact (hd1.div (hasDerivAt_id u) hu'.ne').hasDerivWithinAt
        · intro u hu
          rw [interior_Ioi] at hu
          have hu' : 0 < u := hu
          have hexp : 1 + u * M ≤ Real.exp (u * M) := by linarith [Real.add_one_le_exp (u * M)]
          have hnum : u * M * Real.exp (-(u * M)) - (1 - Real.exp (-(u * M))) ≤ 0 := by
            have h1 := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(u * M))).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
            linarith
          have hden : 0 < u ^ 2 := by positivity
          have : (M * Real.exp (-(u * M)) * u - (1 - Real.exp (-(u * M))) * 1) / u ^ 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
          exact this
      have hle := hanti hkb_pos hkpb_pos (by linarith : (k : ℝ) - b ≤ (k : ℝ) + b)
      exact (div_le_div_iff₀ hkpb_pos hkb_pos).mp hle
    have hnn : 0 ≤ -(1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b)) +
        (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) - b)) := by
      have hdiv := div_le_div_of_nonneg_right hphi hk_pos.le
      have he1 : (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) + b) / (k : ℝ) =
          (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b)) := by
        rw [div_div, mul_comm ((k : ℝ) + b) (k : ℝ)]
      have he2 : (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) - b) / (k : ℝ) =
          (1 - Real.exp (-M) ^ k / Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) - b)) := by
        rw [div_div, mul_comm ((k : ℝ) - b) (k : ℝ)]
      rw [he1, he2] at hdiv
      rw [neg_div]
      linarith
    refine ⟨by simpa [neg_div] using hnn, ?_⟩
    have h1le2 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have : (-1 : ℝ) * (1 - Real.exp (-M) ^ k * Real.exp (-(b * M))) / ((k : ℝ) * ((k : ℝ) + b)) ≤ 0 := by
      rw [neg_one_mul, neg_div]
      linarith
    linarith

/-- Telescoping tail bound `∑' n, dkTerm b M (n + N + 1) ≤ 2 / N` for `N ≥ 1` (`eq:dk-tail`). -/
theorem dkTerm_tail_tsum_le {b M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hM : 0 < M)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ => dkTerm b M (n + 1)) ∧
    (∑' n : ℕ, dkTerm b M (n + 1)) ≤
      (∑ k ∈ Finset.Icc 1 N, dkTerm b M k) + 2 / (N : ℝ) := by
  -- Compare tail with telescoping series g(n) = 2 * (1/(n+N) - 1/(n+N+1))
  let g : ℕ → ℝ := fun n => 2 * (1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ))
  have hg_hasSum : HasSum g (2 / (N : ℝ)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpartial (m : ℕ) : ∑ n ∈ Finset.range m, g n =
        2 / (N : ℝ) - 2 / ((m + N : ℕ) : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        push_cast
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [hpartial]
      have htend : Filter.Tendsto (fun m : ℕ => 2 / ((m + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => ((m + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat N)
        simpa using tendsto_const_nhds.div_atTop h1
      simpa using tendsto_const_nhds.sub htend
    · intro n
      dsimp only [g]
      have h1 : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + N by omega)
      have h2 : ((n + N : ℕ) : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
      have hdiv := div_le_div_of_nonneg_left zero_le_one h1 h2
      linarith
  have htail_le (n : ℕ) : dkTerm b M (n + N + 1) ≤ g n := by
    have hk : 2 ≤ n + N + 1 := by omega
    have hb := (dkTerm_bounds hb0 hb1 hM hk).2
    have h1 : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + N by omega)
    have h2 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + N + 1 by omega)
    have heq : 2 / (((n + N + 1 : ℕ) : ℝ) * (((n + N + 1 : ℕ) : ℝ) - 1)) = g n := by
      dsimp only [g]
      have hsub : ((n + N + 1 : ℕ) : ℝ) - 1 = ((n + N : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      field_simp [h1.ne', h2.ne']
      ring
    linarith
  have htail_nn (n : ℕ) : 0 ≤ dkTerm b M (n + N + 1) :=
    (dkTerm_bounds hb0 hb1 hM (by omega : 2 ≤ n + N + 1)).1
  have htail_sum : Summable (fun n : ℕ => dkTerm b M (n + N + 1)) :=
    Summable.of_nonneg_of_le htail_nn htail_le hg_hasSum.summable
  have hfull_sum : Summable (fun n : ℕ => dkTerm b M (n + 1)) := by
    rw [← summable_nat_add_iff N]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail_sum
  refine ⟨hfull_sum, ?_⟩
  rw [← hfull_sum.sum_add_tsum_nat_add N]
  have hsum_eq : ∑ n ∈ Finset.range N, dkTerm b M (n + 1) = ∑ k ∈ Finset.Icc 1 N, dkTerm b M k := by
    apply Finset.sum_bij (fun n _ => n + 1)
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro n₁ _ n₂ _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, by simp; omega, by omega⟩
    · intro n _; rfl
  rw [hsum_eq]
  have htsum_le : (∑' n : ℕ, dkTerm b M (n + N + 1)) ≤ 2 / (N : ℝ) := by
    rw [← hg_hasSum.tsum_eq]
    exact htail_sum.tsum_le_tsum htail_le hg_hasSum.summable
  have htsum_eq : (∑' n : ℕ, dkTerm b M (n + N + 1)) = ∑' n : ℕ, dkTerm b M (n + N + 1) := rfl
  have htsum_eq' : (∑' i : ℕ, dkTerm b M (i + N + 1)) = ∑' i : ℕ, dkTerm b M (i + N + 1) := htsum_eq
  have htsum_comm : (∑' i : ℕ, dkTerm b M (i + N + 1)) = ∑' i : ℕ, dkTerm b M (N + i + 1) :=
    tsum_congr fun i => by congr 1; omega
  have htsum_comm2 : (∑' i : ℕ, dkTerm b M (N + (i + 1))) = ∑' i : ℕ, dkTerm b M (i + N + 1) :=
    tsum_congr fun i => by congr 1; omega
  linarith [htsum_comm, htsum_comm2, htsum_eq']

/-- Single rational term in `A_64(b)`. -/
def ratATerm (b : ℚ) (k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (k - 1)) / ((k : ℚ) * ((k : ℚ) + b)) + 1 / ((k : ℚ) * ((k : ℚ) - b))

/-- Pure recursive rational sum `∑_{i=0}^{n-1} ratATerm b (i + 2)` (no `Quot.lift`, fast kernel `decide`). -/
def ratASum (b : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ratASum b n + ratATerm b (n + 2)

/-- Pure computable rational 63-term sum `A_64(b) = ∑_{k=2}^{64} ((-1)^{k-1}/(k(k+b)) + 1/(k(k-b)))`. -/
def ratA64 (b : ℚ) : ℚ := ratASum b 63

theorem ratA64_m9_le : ratA64 (2 / 9) ≤ 52071 / 100000 := by
  norm_num [ratA64, ratASum, ratATerm]

theorem ratA64_m10_le : ratA64 (2 / 10) ≤ 51356 / 100000 := by
  norm_num [ratA64, ratASum, ratATerm]

theorem ratA64_m11_le : ratA64 (2 / 11) ≤ 50777 / 100000 := by
  norm_num [ratA64, ratASum, ratATerm]

private theorem ratASum_cast_eq {bQ : ℚ} {b : ℝ} (hbQ : (bQ : ℝ) = b) :
    ∀ n : ℕ, (ratASum bQ n : ℝ) = ∑ k ∈ Finset.Icc (2 : ℕ) (n + 1),
      (((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) * ((k : ℝ) + b)) + 1 / ((k : ℝ) * ((k : ℝ) - b)))
  | 0 => by simp [ratASum]
  | n + 1 => by
    have hins : insert (n + 2) (Finset.Icc (2 : ℕ) (n + 1)) = Finset.Icc (2 : ℕ) (n + 2) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (n + 2) ∉ Finset.Icc (2 : ℕ) (n + 1) := by simp
    rw [ratASum, Rat.cast_add, ratASum_cast_eq hbQ n, ← hins, Finset.sum_insert hnot, add_comm]
    congr 1
    unfold ratATerm
    push_cast [hbQ]
    rfl

private theorem ratA64_cast_eq {bQ : ℚ} {b : ℝ} (hbQ : (bQ : ℝ) = b) :
    (ratA64 bQ : ℝ) = ∑ k ∈ Finset.Icc (2 : ℕ) 64,
      (((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) * ((k : ℝ) + b)) + 1 / ((k : ℝ) * ((k : ℝ) - b))) :=
  ratASum_cast_eq hbQ 63

/-- Isolated series upper bound `∑' n, dkTerm b M (n + 1) ≤ SUp` (kept separate to keep tactics fast). -/
private theorem dkTerm_series_upper_bound {b M : ℝ} {bQ : ℚ}
    (hbQ : (bQ : ℝ) = b) (hb0 : 0 < b) (hb1 : b < 1) (hM : 0 < M)
    {qHi ELo EHi A64Cap : ℝ}
    (hqHi : Real.exp (-(b * M)) ≤ qHi) (hELo : ELo ≤ Real.exp (-M)) (hEHi : Real.exp (-M) ≤ EHi)
    (hA64 : (ratA64 bQ : ℝ) ≤ A64Cap) :
    (∑' n : ℕ, dkTerm b M (n + 1)) ≤
      1 / (1 + b) + (1 - ELo / qHi) / (1 - b) + A64Cap + EHi ^ 2 * qHi + 2 / 64 := by
  let q := Real.exp (-(b * M))
  let E := Real.exp (-M)
  have hq_pos : 0 < q := Real.exp_pos _
  have hE_pos : 0 < E := Real.exp_pos _
  have htail := (dkTerm_tail_tsum_le hb0 hb1 hM (N := 64) (by norm_num)).2
  have hsplit : ∑ k ∈ Finset.Icc 1 64, dkTerm b M k =
      dkTerm b M 1 + ∑ k ∈ Finset.Icc 2 64, dkTerm b M k := by
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 64 := by decide
    have hins : insert 1 (Finset.Icc 2 64) = Finset.Icc 1 64 := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert hmem]
  have hd1 : dkTerm b M 1 ≤ 1 / (1 + b) + (1 - ELo / qHi) / (1 - b) := by
    unfold dkTerm
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one]
    have h1 : (1 - E * q) / (1 + b) ≤ 1 / (1 + b) :=
      div_le_div_of_nonneg_right (by linarith [mul_pos hE_pos hq_pos]) (by linarith)
    have h2 : ELo / qHi ≤ E / q := by
      calc
        ELo / qHi ≤ E / qHi := div_le_div_of_nonneg_right hELo (by linarith)
        _ ≤ E / q := div_le_div_of_nonneg_left hE_pos.le hq_pos hqHi
    have h3 : (1 - E / q) / (1 - b) ≤ (1 - ELo / qHi) / (1 - b) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hsum64 : (∑ k ∈ Finset.Icc (2 : ℕ) 64, dkTerm b M k) ≤ (ratA64 bQ : ℝ) + EHi ^ 2 * qHi := by
    rw [ratA64_cast_eq hbQ]
    have hpt : ∀ k ∈ Finset.Icc (2 : ℕ) 64,
        dkTerm b M k ≤ (((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) * ((k : ℝ) + b)) + 1 / ((k : ℝ) * ((k : ℝ) - b))) +
          (EHi ^ 2 * qHi) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk_pos : (0 : ℝ) < k := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hk_prod_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hk_pos hk1_pos
      have hk_add_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + b) := mul_pos hk_pos (by linarith)
      have hk_sub_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - b) := mul_pos hk_pos (by linarith)
      have hEk_le : E ^ k ≤ EHi ^ 2 := by
        have hE_le1 : E ≤ 1 := by
          dsimp only [E]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : E ^ k ≤ E ^ 2 := pow_le_pow_of_le_one hE_pos.le hE_le1 hk.1
        have h2 : E ^ 2 ≤ EHi ^ 2 := pow_le_pow_left₀ hE_pos.le hEHi 2
        exact h1.trans h2
      have hEq_le : E ^ k * q ≤ EHi ^ 2 * qHi := mul_le_mul hEk_le hqHi hq_pos.le (sq_nonneg _)
      have hden_le : 1 / ((k : ℝ) * ((k : ℝ) + b)) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        have heq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rw [heq]
        exact div_le_div_of_nonneg_left zero_le_one hk_prod_pos (by nlinarith)
      unfold dkTerm
      dsimp only
      have h2nd : (1 - E ^ k / q) / ((k : ℝ) * ((k : ℝ) - b)) ≤ 1 / ((k : ℝ) * ((k : ℝ) - b)) :=
        div_le_div_of_nonneg_right (by linarith [div_pos (pow_pos hE_pos k) hq_pos]) hk_sub_pos.le
      rcases neg_one_pow_eq_or ℝ (k - 1) with hp | hm
      · rw [hp]
        have h1st : (1 * (1 - E ^ k * q)) / ((k : ℝ) * ((k : ℝ) + b)) ≤ 1 / ((k : ℝ) * ((k : ℝ) + b)) :=
          div_le_div_of_nonneg_right (by linarith [mul_pos (pow_pos hE_pos k) hq_pos]) hk_add_pos.le
        have hnn : 0 ≤ (EHi ^ 2 * qHi) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          have hsub : 0 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
            have : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 1) :=
              div_le_div_of_nonneg_left zero_le_one hk1_pos (by linarith)
            linarith
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hsub
        linarith
      · rw [hm]
        have h1st : (-1 * (1 - E ^ k * q)) / ((k : ℝ) * ((k : ℝ) + b)) =
            (-1) / ((k : ℝ) * ((k : ℝ) + b)) + (E ^ k * q) / ((k : ℝ) * ((k : ℝ) + b)) := by ring
        rw [h1st]
        have hrem : (E ^ k * q) / ((k : ℝ) * ((k : ℝ) + b)) ≤
            (EHi ^ 2 * qHi) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          calc
            (E ^ k * q) / ((k : ℝ) * ((k : ℝ) + b))
                = (E ^ k * q) * (1 / ((k : ℝ) * ((k : ℝ) + b))) := by ring
            _ ≤ (EHi ^ 2 * qHi) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              mul_le_mul hEq_le hden_le (div_nonneg zero_le_one hk_add_pos.le)
                (mul_nonneg (sq_nonneg _) (by linarith))
        linarith
    have htele : ∑ k ∈ Finset.Icc (2 : ℕ) 64, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
      have hval : ∑ k ∈ Finset.Icc (2 : ℕ) 64, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / 64 := by
        have haux : ∀ n : ℕ, 1 ≤ n →
            ∑ k ∈ Finset.Icc (2 : ℕ) (n + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
            · simp [Finset.Icc_self]; norm_num
            · have hins : insert (m + 2) (Finset.Icc (2 : ℕ) (m + 1)) = Finset.Icc (2 : ℕ) (m + 2) := by
                ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              have hnot : (m + 2) ∉ Finset.Icc (2 : ℕ) (m + 1) := by simp
              rw [← hins, Finset.sum_insert hnot, ih (by omega)]
              push_cast
              ring
        simpa using haux 63 (by norm_num)
      rw [hval]
      norm_num
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hmul_le := mul_le_mul_of_nonneg_left htele (mul_nonneg (sq_nonneg EHi) (by linarith : 0 ≤ qHi))
    linarith
  have h64 : ((64 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
  rw [h64] at htail
  linarith

private theorem dkTerm_series_nonneg {b M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hM : 0 < M) :
    0 ≤ ∑' n : ℕ, dkTerm b M (n + 1) :=
  tsum_nonneg fun n => by
    cases n with
    | zero =>
      unfold dkTerm
      simp only [zero_add, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one]
      have hE_le1 : Real.exp (-M) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hq_le1 : Real.exp (-(b * M)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hEq1 : Real.exp (-M) / Real.exp (-(b * M)) ≤ 1 := by
        rw [div_le_one (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hEmul : Real.exp (-M) * Real.exp (-(b * M)) ≤ 1 := by
        nlinarith [Real.exp_pos (-M), Real.exp_pos (-(b * M))]
      exact add_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    | succ m => exact (dkTerm_bounds hb0 hb1 hM (by omega : 2 ≤ m + 1 + 1)).1

/-- Master upper-bound bridge for `I_series_val b M < 0` using the exact polynomial-in-`q` identity
`2 q (c cosh c - sinh c) = (c - 1) + (c + 1) q²` and `2 q (cosh c - 1) = (1 - q)²`. -/
theorem I_series_val_neg_of_brackets {b M : ℝ} {bQ : ℚ}
    (hbQ : (bQ : ℝ) = b) (hb0 : 0 < b) (hb1 : b < 1) (hM : 0 < M)
    {qLo qHi ELo EHi A64Cap : ℝ}
    (hqLo : qLo ≤ Real.exp (-(b * M))) (hqHi : Real.exp (-(b * M)) ≤ qHi)
    (hqLo_pos : 0 < qLo) (hqHi_le1 : qHi ≤ 1)
    (hELo : ELo ≤ Real.exp (-M)) (hEHi : Real.exp (-M) ≤ EHi) (_hELo_nn : 0 ≤ ELo)
    (hA64 : (ratA64 bQ : ℝ) ≤ A64Cap)
    (hCap :
      let c := b * M;
      let LHi : ℝ := 69315 / 100000;
      let SUp := 1 / (1 + b) + (1 - ELo / qHi) / (1 - b) + A64Cap + EHi ^ 2 * qHi + 2 / 64;
      let etaLo := (1 - qHi) / c;
      let etaHi := (1 - qLo) / c;
      let brUp := M * (1 - etaLo) - qLo * (M - 2 * LHi);
      -((c - 1) + (c + 1) * qLo ^ 2) / (b ^ 2 * M) +
        (2 * LHi / c) * (1 - qLo) ^ 2 +
        (2 * qHi / M) * SUp +
        max (brUp * etaLo) (brUp * etaHi) < 0)
    (hC0_nn : 0 ≤ M - 2 * (69315 / 100000 : ℝ)) :
    I_series_val b M < 0 := by
  let c := b * M
  let q := Real.exp (-c)
  let E := Real.exp (-M)
  let L := Real.log 2
  let eta := (1 - q) / c
  let C0 := M - 2 * L + 2 * Real.log (1 + E)
  have hc : 0 < c := mul_pos hb0 hM
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le1 : q ≤ 1 := hqHi.trans hqHi_le1
  have hE_pos : 0 < E := Real.exp_pos _
  have hL_hi : L ≤ 69315 / 100000 := log_two_bracket.2
  -- Exact polynomial-in-q identities:
  have h2qcosh : 2 * q * Real.cosh c = 1 + q ^ 2 := by
    dsimp only [q]
    rw [Real.cosh_eq]
    have h1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-c) * Real.exp (-c) = Real.exp (-c) ^ 2 := by ring
    linarith [show 2 * Real.exp (-c) * ((Real.exp c + Real.exp (-c)) / 2) =
      Real.exp (-c) * Real.exp c + Real.exp (-c) * Real.exp (-c) by ring]
  have h2qsinh : 2 * q * Real.sinh c = 1 - q ^ 2 := by
    dsimp only [q]
    rw [Real.sinh_eq]
    have h1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-c) * Real.exp (-c) = Real.exp (-c) ^ 2 := by ring
    linarith [show 2 * Real.exp (-c) * ((Real.exp c - Real.exp (-c)) / 2) =
      Real.exp (-c) * Real.exp c - Real.exp (-c) * Real.exp (-c) by ring]
  have hT1 : 2 * q * (-(c * Real.cosh c - Real.sinh c) / (b ^ 2 * M)) ≤
      -((c - 1) + (c + 1) * qLo ^ 2) / (b ^ 2 * M) := by
    have heq : 2 * q * (-(c * Real.cosh c - Real.sinh c) / (b ^ 2 * M)) =
        -((c - 1) + (c + 1) * q ^ 2) / (b ^ 2 * M) := by
      have hnum : 2 * q * (c * Real.cosh c - Real.sinh c) = (c - 1) + (c + 1) * q ^ 2 := by
        calc
          2 * q * (c * Real.cosh c - Real.sinh c)
              = c * (2 * q * Real.cosh c) - (2 * q * Real.sinh c) := by ring
          _ = c * (1 + q ^ 2) - (1 - q ^ 2) := by rw [h2qcosh, h2qsinh]
          _ = (c - 1) + (c + 1) * q ^ 2 := by ring
      field_simp [hb0.ne', hM.ne']
      linarith
    rw [heq]
    have hq2 : qLo ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hqLo_pos.le hqLo 2
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hT2 : 2 * q * ((2 * L / c) * (Real.cosh c - 1)) ≤
      (2 * (69315 / 100000 : ℝ) / c) * (1 - qLo) ^ 2 := by
    have heq : 2 * q * ((2 * L / c) * (Real.cosh c - 1)) = (2 * L / c) * (1 - q) ^ 2 := by
      have hnum : 2 * q * (Real.cosh c - 1) = (1 - q) ^ 2 := by linarith
      have : 2 * q * ((2 * L / c) * (Real.cosh c - 1)) = (2 * L / c) * (2 * q * (Real.cosh c - 1)) := by ring
      rw [this, hnum]
    rw [heq]
    have h1q : (1 - q) ^ 2 ≤ (1 - qLo) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hL_nn : 0 ≤ L := by linarith [half_lt_log_two]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hc.le) h1q (sq_nonneg _) (by positivity)
  -- Series upper bound: ∑' n, dkTerm b M (n + 1) ≤ SUp
  have hS_bound : (∑' n : ℕ, dkTerm b M (n + 1)) ≤
      1 / (1 + b) + (1 - ELo / qHi) / (1 - b) + A64Cap + EHi ^ 2 * qHi + 2 / 64 :=
    dkTerm_series_upper_bound hbQ hb0 hb1 hM hqHi hELo hEHi hA64
  have hS_nn : 0 ≤ ∑' n : ℕ, dkTerm b M (n + 1) := dkTerm_series_nonneg hb0 hb1 hM
  have hT3 : 2 * q * ((1 / M) * (∑' n : ℕ, dkTerm b M (n + 1))) ≤
      (2 * qHi / M) * (1 / (1 + b) + (1 - ELo / qHi) / (1 - b) + A64Cap + EHi ^ 2 * qHi + 2 / 64) := by
    have heq : 2 * q * ((1 / M) * (∑' n : ℕ, dkTerm b M (n + 1))) =
        (2 * q / M) * (∑' n : ℕ, dkTerm b M (n + 1)) := by ring
    rw [heq]
    have hqM : 2 * q / M ≤ 2 * qHi / M := div_le_div_of_nonneg_right (by linarith) hM.le
    have hqHiM : 0 ≤ 2 * qHi / M := div_nonneg (by linarith) hM.le
    exact mul_le_mul hqM hS_bound hS_nn hqHiM
  -- Term 4: (M - M * eta - q * C0) * eta
  have heta_lo : (1 - qHi) / c ≤ eta := div_le_div_of_nonneg_right (by linarith) hc.le
  have heta_hi : eta ≤ (1 - qLo) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  have heta_nn : 0 ≤ eta := div_nonneg (by linarith) hc.le
  have hC0_ge : M - 2 * (69315 / 100000 : ℝ) ≤ C0 := by
    have hlog1E : 0 ≤ Real.log (1 + E) := Real.log_nonneg (by linarith)
    dsimp only [C0]
    linarith
  have hT4 : (M - M * eta - q * C0) * eta ≤
      max ((M * (1 - (1 - qHi) / c) - qLo * (M - 2 * (69315 / 100000 : ℝ))) * ((1 - qHi) / c))
          ((M * (1 - (1 - qHi) / c) - qLo * (M - 2 * (69315 / 100000 : ℝ))) * ((1 - qLo) / c)) := by
    set brUp := M * (1 - (1 - qHi) / c) - qLo * (M - 2 * (69315 / 100000 : ℝ))
    have hbr : M - M * eta - q * C0 ≤ brUp := by
      have h1 : M * ((1 - qHi) / c) ≤ M * eta := mul_le_mul_of_nonneg_left heta_lo hM.le
      have h2 : qLo * (M - 2 * (69315 / 100000 : ℝ)) ≤ q * C0 :=
        mul_le_mul hqLo hC0_ge hC0_nn hq_pos.le
      dsimp only [brUp]
      linarith
    have hstep1 : (M - M * eta - q * C0) * eta ≤ brUp * eta :=
      mul_le_mul_of_nonneg_right hbr heta_nn
    have hstep2 : brUp * eta ≤ max (brUp * ((1 - qHi) / c)) (brUp * ((1 - qLo) / c)) := by
      rcases le_total 0 brUp with hpos | hneg
      · exact (mul_le_mul_of_nonneg_left heta_hi hpos).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left heta_lo hneg).trans (le_max_left _ _)
    exact hstep1.trans hstep2
  unfold I_series_val
  dsimp only at hCap ⊢
  linarith [show 2 * q * (-(c * Real.cosh c - Real.sinh c) / (b ^ 2 * M) +
      (2 * L / c) * (Real.cosh c - 1) + (1 / M) * ∑' n : ℕ, dkTerm b M (n + 1)) =
      2 * q * (-(c * Real.cosh c - Real.sinh c) / (b ^ 2 * M)) +
      2 * q * ((2 * L / c) * (Real.cosh c - 1)) +
      2 * q * ((1 / M) * ∑' n : ℕ, dkTerm b M (n + 1)) by ring]

/-- Certified `I_{μ, M} < 0` for all three multiplicities `m = 9, 10, 11` (Table `tab:m9-11`). -/
theorem m9_m10_m11_I_series_neg :
    I_series_val (2 / 9) (51 / 10) < 0 ∧
    I_series_val (2 / 10) (9 / 2) < 0 ∧
    I_series_val (2 / 11) (21 / 5) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · -- m = 9: b = 2/9, M = 51/10, c = 17/15
    have hq := exp_neg_bracket (x := (17 / 15 : ℝ)) (a := 32195 / 100000) (b := 32196 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    have hE := exp_neg_bracket (x := (51 / 10 : ℝ)) (a := 609 / 100000) (b := 610 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    apply I_series_val_neg_of_brackets (bQ := 2 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (qLo := 32195 / 100000) (qHi := 32196 / 100000) (ELo := 609 / 100000) (EHi := 610 / 100000)
      (A64Cap := 52071 / 100000)
      (by convert hq.1 using 2; norm_num) (by convert hq.2 using 2; norm_num)
      (by norm_num) (by norm_num) hE.1 hE.2 (by norm_num)
      (by simpa using (Rat.cast_le (K := ℝ)).mpr ratA64_m9_le) (by norm_num) (by norm_num)
  · -- m = 10: b = 2/10, M = 9/2, c = 9/10
    have hq := exp_neg_bracket (x := (9 / 10 : ℝ)) (a := 40656 / 100000) (b := 40657 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    have hE := exp_neg_bracket (x := (9 / 2 : ℝ)) (a := 1110 / 100000) (b := 1111 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    apply I_series_val_neg_of_brackets (bQ := 2 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (qLo := 40656 / 100000) (qHi := 40657 / 100000) (ELo := 1110 / 100000) (EHi := 1111 / 100000)
      (A64Cap := 51356 / 100000)
      (by convert hq.1 using 2; norm_num) (by convert hq.2 using 2; norm_num)
      (by norm_num) (by norm_num) hE.1 hE.2 (by norm_num)
      (by simpa using (Rat.cast_le (K := ℝ)).mpr ratA64_m10_le) (by norm_num) (by norm_num)
  · -- m = 11: b = 2/11, M = 21/5, c = 42/55
    have hq := exp_neg_bracket (x := (42 / 55 : ℝ)) (a := 46596 / 100000) (b := 46597 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    have hE := exp_neg_bracket (x := (21 / 5 : ℝ)) (a := 1499 / 100000) (b := 1500 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    apply I_series_val_neg_of_brackets (bQ := 2 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (qLo := 46596 / 100000) (qHi := 46597 / 100000) (ELo := 1499 / 100000) (EHi := 1500 / 100000)
      (A64Cap := 50777 / 100000)
      (by convert hq.1 using 2; norm_num) (by convert hq.2 using 2; norm_num)
      (by norm_num) (by norm_num) hE.1 hE.2 (by norm_num)
      (by simpa using (Rat.cast_le (K := ℝ)).mpr ratA64_m11_le) (by norm_num) (by norm_num)

/-- Master theorem: all scalar barriers (`ζ₀ < 0`, `I_{μ, M} < 0`) and rectangle compensation
conditions (`b M < 3/2`, `H₀ ≤ M`, `C(H₀) + 1/20 < J_b(M)`) for `m = 9, 10, 11` are certified! -/
theorem m9_m10_m11_all_barriers_certified :
    (zeta0 (2 / 9) (51 / 10) < 0 ∧ I_series_val (2 / 9) (51 / 10) < 0 ∧
      (2 / 9 : ℝ) * (51 / 10) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 9)) + 1 / 20 < rectJb (2 / 9) (51 / 10)) ∧
    (zeta0 (2 / 10) (9 / 2) < 0 ∧ I_series_val (2 / 10) (9 / 2) < 0 ∧
      (2 / 10 : ℝ) * (9 / 2) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 10)) + 1 / 20 < rectJb (2 / 10) (9 / 2)) ∧
    (zeta0 (2 / 11) (21 / 5) < 0 ∧ I_series_val (2 / 11) (21 / 5) < 0 ∧
      (2 / 11 : ℝ) * (21 / 5) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 11)) + 1 / 20 < rectJb (2 / 11) (21 / 5)) := by
  obtain ⟨z9, z10, z11⟩ := m9_m10_m11_zeta0_neg
  obtain ⟨i9, i10, i11⟩ := m9_m10_m11_I_series_neg
  obtain ⟨⟨b9, _, r9⟩, ⟨b10, _, r10⟩, ⟨b11, _, r11⟩⟩ := m9_m10_m11_rect_comp_certified
  exact ⟨⟨z9, i9, b9, r9⟩, ⟨z10, i10, b10, r10⟩, ⟨z11, i11, b11, r11⟩⟩

#print axioms m9_m10_m11_zeta0_neg
#print axioms dkTerm_bounds
#print axioms dkTerm_tail_tsum_le
#print axioms m9_m10_m11_I_series_neg
#print axioms m9_m10_m11_all_barriers_certified
end VortexM2
