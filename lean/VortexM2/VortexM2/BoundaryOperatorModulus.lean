import VortexM2.NearBoundaryModulus
import VortexM2.FarBoundaryModulus
import VortexM2.DiagonalOperator

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

/-! # Step 2.3: Combined Wide-Cone Boundary-Operator Modulus (`thm:moduli`(i) & (iii))

Combines `near_boundary_integrals_wide` (`525 r(1 - log r)`) and
`far_boundary_integrals_wide` (`102 r`) on `[0, π]` to prove:
- `oldCenter_wide_cone`: `0 ≤ oldCenter s ≤ min (2 * s) (16 / 5)` on `(0, π]`;
- `wide_cone_multiplier_diff_le`: `|B_{G₁}(d)/(d L(d)) - B_{G₀}(d)/(d L(d))| ≤ 110 r (1 - log r)`;
- `wide_cone_source_diff_le`: `|sourceDerivativeRow G₁ H d (G₁ d) - sourceDerivativeRow G₀ H d (G₀ d)| ≤ 517 r (1 - log r) M`;
- `wide_cone_principal_diff_le`: combined principal boundary-operator difference
  `≤ 650 r (1 - log r)` (`110 + 517 = 627 ≤ 650`).
-/

private lemma bern6_nonneg {u b0 b1 b2 b3 b4 b5 b6 : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5) (h6 : 0 ≤ b6) :
    0 ≤ b0 * (1 - u) ^ 6 + 6 * b1 * u * (1 - u) ^ 5 + 15 * b2 * u ^ 2 * (1 - u) ^ 4 +
      20 * b3 * u ^ 3 * (1 - u) ^ 3 + 15 * b4 * u ^ 4 * (1 - u) ^ 2 +
      6 * b5 * u ^ 5 * (1 - u) + b6 * u ^ 6 := by
  have hu' : 0 ≤ 1 - u := by linarith
  positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem oldCoefficients_tail6_le :
    ((oldCoefficients.drop 6).map abs).sum ≤ (35 / 1000 : ℚ) := by
  norm_num [oldCoefficients, List.drop, List.map, List.sum, abs_eq_max_neg, max_def]

private noncomputable def oldPoly6 (z : ℝ) : ℝ :=
  let x := 2 * z - 1
  (-14790313680995317 / 10000000000000000 : ℝ) * 1 +
  (4401185093081361 / 10000000000000000 : ℝ) * x +
  (213311757995323 / 500000000000000 : ℝ) * (2 * x ^ 2 - 1) +
  (-2293337042365729 / 10000000000000000 : ℝ) * (4 * x ^ 3 - 3 * x) +
  (-1945454982554283 / 125000000000000000 : ℝ) * (8 * x ^ 4 - 8 * x ^ 2 + 1) +
  (14967833195218161 / 250000000000000000 : ℝ) * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x)

private theorem oldPoly6_lower_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    oldPoly6 z - 35 / 1000 ≤ centerPolynomial oldCoefficients z := by
  have htail : |∑ n ∈ Finset.range (oldCoefficients.length - 6),
      (oldCoefficients.getD (n + 6) 0 : ℝ) * chebEval (n + 6) (2 * z - 1)| ≤ 35 / 1000 := by
    have h2' : ((((oldCoefficients.drop 6).map abs).sum : ℚ) : ℝ) ≤ ((35 / 1000 : ℚ) : ℝ) := by
      exact_mod_cast oldCoefficients_tail6_le
    have h2'' : (((35 / 1000 : ℚ) : ℝ)) = (35 / 1000 : ℝ) := by norm_num
    rw [h2''] at h2'
    have h3 : (Finset.range (oldCoefficients.length - 6)).sum
        (fun n => |(oldCoefficients.getD (n + 6) 0 : ℝ)|) =
        ((((oldCoefficients.drop 6).map abs).sum : ℚ) : ℝ) := by
      have hlen : oldCoefficients.length - 6 = (oldCoefficients.drop 6).length := by
        simp [List.length_drop]
      rw [hlen, ← list_abs_sum (oldCoefficients.drop 6), Rat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hget : (oldCoefficients.drop 6).getD n 0 = oldCoefficients.getD (n + 6) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]
      rw [hget]
      exact_mod_cast (rfl : |oldCoefficients.getD (n + 6) 0| = |oldCoefficients.getD (n + 6) 0|)
    have htr : |∑ n ∈ Finset.range (oldCoefficients.length - 6),
        (oldCoefficients.getD (n + 6) 0 : ℝ) * chebEval (n + 6) (2 * z - 1)| ≤
        ∑ n ∈ Finset.range (oldCoefficients.length - 6), |(oldCoefficients.getD (n + 6) 0 : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (chebEval_abs_le_one (n + 6) (by linarith) (by linarith))
    exact htr.trans (h3.le.trans h2')
  have hsplit : centerPolynomial oldCoefficients z = oldPoly6 z +
      ∑ n ∈ Finset.range (oldCoefficients.length - 6),
        (oldCoefficients.getD (n + 6) 0 : ℝ) * chebEval (n + 6) (2 * z - 1) := by
    unfold centerPolynomial
    have hlen : oldCoefficients.length = 6 + (oldCoefficients.length - 6) := by
      decide
    rw [hlen, Finset.sum_range_add]
    have hfirst : ∑ x ∈ Finset.range 6,
        (oldCoefficients.getD x 0 : ℝ) * chebEval x (2 * z - 1) = oldPoly6 z := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, oldCoefficients,
        List.getD_cons_zero, List.getD_cons_succ, chebEval, oldPoly6]
      push_cast; ring
    rw [hfirst]
    have hrest : ∑ n ∈ Finset.range (oldCoefficients.length - 6),
        (oldCoefficients.getD (6 + n) 0 : ℝ) * chebEval (6 + n) (2 * z - 1) =
        ∑ n ∈ Finset.range (oldCoefficients.length - 6),
        (oldCoefficients.getD (n + 6) 0 : ℝ) * chebEval (n + 6) (2 * z - 1) :=
      Finset.sum_congr rfl fun n _ => by rw [add_comm 6 n]
    rw [hrest]
    simp [Nat.add_sub_cancel_left]
  rw [hsplit]
  linarith [neg_abs_le (∑ n ∈ Finset.range (oldCoefficients.length - 6),
    (oldCoefficients.getD (n + 6) 0 : ℝ) * chebEval (n + 6) (2 * z - 1))]

private theorem oldPoly6_factor_le_two {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - z * (oldPoly6 z - 35 / 1000) ≤ 2 := by
  suffices h : 0 ≤ 1 + z * (oldPoly6 z - 35 / 1000) by linarith
  by_cases h1 : z ≤ 1 / 4
  · let u := 4 * z
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hz : z = u / 4 := by dsimp [u]; ring
    rw [hz]
    have heq : 1 + (u / 4) * (oldPoly6 (u / 4) - 35 / 1000) =
        (1/1 : ℝ) * (1 - u) ^ 6 +
        6 * (235691378856023377/250000000000000000 : ℝ) * u * (1 - u) ^ 5 +
        15 * (26169786591571900561/30000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        20 * (7792932772921455691/10000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        15 * (2515750449001455853/3750000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        6 * (209264378371578967/375000000000000000 : ℝ) * u ^ 5 * (1 - u) +
        (45027751713857129/100000000000000000 : ℝ) * u ^ 6 := by
      unfold oldPoly6; ring
    rw [heq]; exact bern6_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : z ≤ 1 / 2
  · let u := 4 * (z - 1 / 4)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hz : z = 1 / 4 + u / 4 := by dsimp [u]; ring
    rw [hz]
    have heq : 1 + (1 / 4 + u / 4) * (oldPoly6 (1 / 4 + u / 4) - 35 / 1000) =
        (45027751713857129/100000000000000000 : ℝ) * (1 - u) ^ 6 +
        6 * (256887518964699001/750000000000000000 : ℝ) * u * (1 - u) ^ 5 +
        15 * (299779357072288841/1250000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        20 * (1516674703282271717/10000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        15 * (859961948336183811/10000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        6 * (131764993827631297/3000000000000000000 : ℝ) * u ^ 5 * (1 - u) +
        (10945369012347009/500000000000000000 : ℝ) * u ^ 6 := by
      unfold oldPoly6; ring
    rw [heq]; exact bern6_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : z ≤ 5 / 8
  · let u := 8 * (z - 1 / 2)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hz : z = 1 / 2 + u / 8 := by dsimp [u]; ring
    rw [hz]
    have heq : 1 + (1 / 2 + u / 8) * (oldPoly6 (1 / 2 + u / 8) - 35 / 1000) =
        (10945369012347009/500000000000000000 : ℝ) * (1 - u) ^ 6 +
        6 * (13050329678922973/1200000000000000000 : ℝ) * u * (1 - u) ^ 5 +
        15 * (194828494006019491/40000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        20 * (34329081740493839/10000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        15 * (466091824699931789/80000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        6 * (1064733125164418441/96000000000000000000 : ℝ) * u ^ 5 * (1 - u) +
        (466660556467911677/25600000000000000000 : ℝ) * u ^ 6 := by
      unfold oldPoly6; ring
    rw [heq]; exact bern6_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : z ≤ 3 / 4
  · let u := 8 * (z - 5 / 8)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hz : z = 5 / 8 + u / 8 := by dsimp [u]; ring
    rw [hz]
    have heq : 1 + (5 / 8 + u / 8) * (oldPoly6 (5 / 8 + u / 8) - 35 / 1000) =
        (466660556467911677/25600000000000000000 : ℝ) * (1 - u) ^ 6 +
        6 * (4870442096689838273/192000000000000000000 : ℝ) * u * (1 - u) ^ 5 +
        15 * (16501430180004597689/480000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        20 * (3541100954329247537/80000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        15 * (1619604013161208117/30000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        6 * (62655437788233057/1000000000000000000 : ℝ) * u ^ 5 * (1 - u) +
        (34912744668664889/500000000000000000 : ℝ) * u ^ 6 := by
      unfold oldPoly6; ring
    rw [heq]; exact bern6_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · let u := 4 * (z - 3 / 4)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hz : z = 3 / 4 + u / 4 := by dsimp [u]; ring
    rw [hz]
    have heq : 1 + (3 / 4 + u / 4) * (oldPoly6 (3 / 4 + u / 4) - 35 / 1000) =
        (34912744668664889/500000000000000000 : ℝ) * (1 - u) ^ 6 +
        6 * (4208279621776161/50000000000000000 : ℝ) * u * (1 - u) ^ 5 +
        15 * (346917571244996501/3750000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        20 * (913092919038439147/10000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        15 * (2524964888933790809/30000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        6 * (137249888844925093/1500000000000000000 : ℝ) * u ^ 5 * (1 - u) +
        (4192116147077897/25000000000000000 : ℝ) * u ^ 6 := by
      unfold oldPoly6; ring
    rw [heq]; exact bern6_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The initial `m = 2` candidate `clampedCandidate oldCoefficients` lies in the wide cone
`0 ≤ G₀(s) ≤ min (2 s) (16 / 5)` for all `s ∈ (0, π]`. -/
theorem oldCenter_wide_cone {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) Real.pi) :
    0 ≤ clampedCandidate oldCoefficients s ∧
    clampedCandidate oldCoefficients s ≤ 2 * s ∧
    clampedCandidate oldCoefficients s ≤ 16 / 5 := by
  have hsD : s ∈ Icc (0 : ℝ) Real.pi := ⟨hs.1.le, hs.2⟩
  rw [show clampedCandidate oldCoefficients s = candidateProfile oldCoefficients s from
    clampedCandidate_matches oldCoefficients (⟨s, hsD⟩ : PhaseInterval)]
  have hlo : 0 ≤ candidateProfile oldCoefficients s :=
    (by linarith [hs.1] : (0 : ℝ) ≤ s / 2).trans
      (candidate_lower_cone oldCoefficients oldCoeff_neg hs.1.le hs.2)
  obtain ⟨hz0, hz1⟩ := centerZ_range hs.1 hs.2
  have hpoly : oldPoly6 (centerZ s) - 35 / 1000 ≤ centerPolynomial oldCoefficients (centerZ s) :=
    oldPoly6_lower_bound hz0.le hz1
  have hfac : 1 - centerZ s * centerPolynomial oldCoefficients (centerZ s) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hpoly hz0.le
    have h2 := oldPoly6_factor_le_two hz0.le hz1
    linarith
  have ha0 : 0 ≤ centerA s := by
    unfold centerA
    have h2 : 0 < 2 * Real.pi := by positivity
    have hdiv : s / (2 * Real.pi) ≤ 1 := (div_le_iff₀ h2).mpr (by linarith [hs.2, Real.pi_pos])
    exact mul_nonneg hs.1.le (sub_nonneg.mpr hdiv)
  have ha_le_s : centerA s ≤ s := by
    unfold centerA
    exact mul_le_of_le_one_right hs.1.le (by linarith [div_nonneg hs.1.le (by positivity : 0 ≤ 2 * Real.pi)])
  have ha_le_half_pi : centerA s ≤ Real.pi / 2 := by
    unfold centerA
    have hsq : 0 ≤ (s - Real.pi) ^ 2 / (2 * Real.pi) := by positivity
    have heq : Real.pi / 2 - s * (1 - s / (2 * Real.pi)) = (s - Real.pi) ^ 2 / (2 * Real.pi) := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hG_le : candidateProfile oldCoefficients s ≤ centerA s * 2 := by
    unfold candidateProfile
    exact mul_le_mul_of_nonneg_left hfac ha0
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  exact ⟨hlo, by linarith, by linarith⟩

/-- Wide-cone multiplier perturbation modulus (`thm:moduli`(iii), `m = 2`):
`|B_{G₁}(d)/(d L(d)) - B_{G₀}(d)/(d L(d))| ≤ 110 r (1 - log r)`. -/
theorem wide_cone_multiplier_diff_le {G₀ G₁ : ℝ → ℝ} {d r : ℝ}
    (hG₀ : Measurable G₀) (hG₁ : Measurable G₁)
    (hd : 0 < d) (hdπ : d ≤ Real.pi) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (h0_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₀ s)
    (h0_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 2 * s)
    (h0_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 16 / 5)
    (h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s)
    (hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ r * s) :
    |boundaryMultiplier G₁ d (G₁ d) / (d * endpointWeight d) -
     boundaryMultiplier G₀ d (G₀ d) / (d * endpointWeight d)| ≤
      110 * r * (1 - Real.log r) := by
  let L := endpointWeight d
  let S := min (4 * d) Real.pi
  have hL : 1 ≤ L := endpointWeight_ge_one ⟨d, hd.le, hdπ⟩ hd
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hS0 : 0 ≤ S := le_min (by positivity) Real.pi_pos.le
  have hSπ : S ≤ Real.pi := min_le_right _ _
  have hlog_ge1 : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  have h1_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₁ s ≤ 33 / 10 := by
    intro s hs
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h0 := h0_cap s hs
    have hd' := (abs_le.mp (hdiff s hs)).2
    have hrs : r * s ≤ (1 / 100 : ℝ) * 3.15 :=
      mul_le_mul hr1 (hs.2.trans hpi.le) hs.1.le (by norm_num)
    linarith
  have hd_mem : d ∈ Ioc (0 : ℝ) Real.pi := ⟨hd, hdπ⟩
  have hI0 : IntervalIntegrable (fun s => Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s)) volume 0 Real.pi :=
    weightedBoundary_intervalIntegrable hG₀ ⟨hd.le, hdπ⟩ (h0_nn d hd_mem) h0_nn h0_cap
  have hI1 : IntervalIntegrable (fun s => Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s)) volume 0 Real.pi :=
    weightedBoundary_intervalIntegrable hG₁ ⟨hd.le, hdπ⟩ (h1_nn d hd_mem) h1_nn h1_cap
  have hmW0 : Measurable (fun s => kernelW d (G₀ d) s (G₀ s)) := measurable_kernelW_phase d (G₀ d) hG₀
  have hmW1 : Measurable (fun s => kernelW d (G₁ d) s (G₁ s)) := measurable_kernelW_phase d (G₁ d) hG₁
  let fA : ℝ → ℝ := fun s => Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)|
  let fB : ℝ → ℝ := fun s => |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelW d (G₀ d) s (G₀ s)|
  have hfA_int : IntervalIntegrable fA volume 0 Real.pi := by
    have hdom : IntervalIntegrable (fun s => |Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s)| +
        Real.exp (16 / 5) * |Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s)|) volume 0 Real.pi :=
      hI1.abs.add (hI0.abs.const_mul _)
    have hm : Measurable fA :=
      (Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmW1.sub hmW0))
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 Real.pi), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hs
    dsimp only [fA]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have htri := abs_sub (kernelW d (G₁ d) s (G₁ s)) (kernelW d (G₀ d) s (G₀ s))
    have h1 := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-(G₁ s))).le
    have he1 : Real.exp (-(G₁ s)) * |kernelW d (G₁ d) s (G₁ s)| =
        |Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_ratio : Real.exp (-(G₁ s)) ≤ Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [h1_nn s hs, h0_cap s hs])
    have he2 : Real.exp (-(G₁ s)) * |kernelW d (G₀ d) s (G₀ s)| ≤
        Real.exp (16 / 5) * |Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp_ratio (abs_nonneg _)
    linarith
  have hfB_int : IntervalIntegrable fB volume 0 Real.pi := by
    have hdom : IntervalIntegrable (fun s => (2 * Real.exp (16 / 5)) *
        |Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s)|) volume 0 Real.pi :=
      hI0.abs.const_mul _
    have hm : Measurable fB :=
      (continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
        (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmW0)
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 Real.pi), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hs
    dsimp only [fB]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hle1 : Real.exp (-(G₁ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hs])
    have hle0 : Real.exp (-(G₀ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h0_nn s hs])
    have hdiff_e : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ 2 * Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
      have h2 : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.exp_pos (-(G₁ s)), hle0], by linarith [Real.exp_pos (-(G₀ s)), hle1]⟩
      have hge1 : 1 ≤ Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [h0_cap s hs])
      linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiff_e (abs_nonneg _)
  -- Rewrite difference as normalized integral and bound by ∫ (fA + fB)
  have hdiff_eq : boundaryMultiplier G₁ d (G₁ d) / (d * L) - boundaryMultiplier G₀ d (G₀ d) / (d * L) =
      (1 / (4 * Real.pi * d * L)) *
        (∫ s in (0 : ℝ)..Real.pi,
          (Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s) - Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s))) := by
    unfold boundaryMultiplier
    rw [intervalIntegral.integral_sub hI1 hI0]
    dsimp only [L]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * d * L))]
  have habs_le : |∫ s in (0 : ℝ)..Real.pi,
        (Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s) - Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s))| ≤
      (∫ s in (0 : ℝ)..Real.pi, fA s) + (∫ s in (0 : ℝ)..Real.pi, fB s) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    rw [← intervalIntegral.integral_add hfA_int hfB_int,
      intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    refine integral_mono_ae (hI1.sub hI0).abs.1 (hfA_int.add hfB_int).1 ?_
    refine Filter.Eventually.of_forall fun s => ?_
    dsimp only
    have hsplit : Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s) - Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s) =
        Real.exp (-(G₁ s)) * (kernelW d (G₁ d) s (G₁ s) - kernelW d (G₀ d) s (G₀ s)) +
        (Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))) * kernelW d (G₀ d) s (G₀ s) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    dsimp only [fA, fB]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  have hmain : (1 / (4 * Real.pi * d * L)) *
      |∫ s in (0 : ℝ)..Real.pi,
        (Real.exp (-(G₁ s)) * kernelW d (G₁ d) s (G₁ s) - Real.exp (-(G₀ s)) * kernelW d (G₀ d) s (G₀ s))| ≤
      (1 / (4 * Real.pi * d * L)) * (∫ s in (0 : ℝ)..Real.pi, fA s) +
      (1 / (4 * Real.pi * d * L)) * (∫ s in (0 : ℝ)..Real.pi, fB s) := by
    have h := mul_le_mul_of_nonneg_left habs_le (by positivity : 0 ≤ 1 / (4 * Real.pi * d * L))
    linarith
  obtain ⟨hN1, _, hN3, _⟩ := near_boundary_integrals_wide hG₀ hG₁ hd hdπ hr0 hr1 h0_nn h0_cone h0_cap h1_nn hdiff
  by_cases h4d : 4 * d ≤ Real.pi
  · have hSeq : S = 4 * d := min_eq_left h4d
    obtain ⟨hF1, hF2, _, _⟩ := far_boundary_integrals_wide hG₀ hG₁ hd h4d hr0 hr1 h0_nn h0_cone h0_cap h1_nn hdiff
    have hfA_split : (∫ s in (0 : ℝ)..Real.pi, fA s) =
        (∫ s in (0 : ℝ)..S, fA s) + (∫ s in (4 * d)..Real.pi, fA s) := by
      rw [hSeq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hfA_int.mono_set (by rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right h4d))
        (hfA_int.mono_set (by rw [uIcc_of_le h4d, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left (by positivity)))).symm
    have hfB_split : (∫ s in (0 : ℝ)..Real.pi, fB s) =
        (∫ s in (0 : ℝ)..S, fB s) + (∫ s in (4 * d)..Real.pi, fB s) := by
      rw [hSeq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hfB_int.mono_set (by rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right h4d))
        (hfB_int.mono_set (by rw [uIcc_of_le h4d, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left (by positivity)))).symm
    rw [hfA_split, hfB_split] at hmain
    have hlog_r : r ≤ r * (1 - Real.log r) := by nlinarith [hr0, hlog_ge1]
    linarith only [hmain, hN1, hN3, hF1, hF2, hlog_r]
  · have hSeq : min (4 * d) Real.pi = Real.pi := min_eq_right (le_of_not_ge h4d)
    rw [hSeq] at hN1 hN3
    dsimp only [L, fA, fB] at hmain
    have hlog_r : r ≤ r * (1 - Real.log r) := by nlinarith [hr0, hlog_ge1]
    linarith only [hmain, hN1, hN3, hlog_r, hr0]

/-- Wide-cone source-row perturbation modulus (`thm:moduli`(i) source part, `m = 2`):
for any measurable `H` with `|H s| ≤ M s`,
`|sourceDerivativeRow G₁ H d (G₁ d) - sourceDerivativeRow G₀ H d (G₀ d)| ≤ 517 r (1 - log r) M`. -/
theorem wide_cone_source_diff_le {G₀ G₁ H : ℝ → ℝ} {d r M : ℝ}
    (hG₀ : Measurable G₀) (hG₁ : Measurable G₁) (hH : Measurable H)
    (hd : 0 < d) (hdπ : d ≤ Real.pi) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hM : 0 ≤ M)
    (h0_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₀ s)
    (h0_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 2 * s)
    (h0_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 16 / 5)
    (h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s)
    (hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ r * s)
    (hHb : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |H s| ≤ M * s) :
    |sourceDerivativeRow G₁ H d (G₁ d) - sourceDerivativeRow G₀ H d (G₀ d)| ≤
      517 * r * (1 - Real.log r) * M := by
  let L := endpointWeight d
  let S := min (4 * d) Real.pi
  have hL : 1 ≤ L := endpointWeight_ge_one ⟨d, hd.le, hdπ⟩ hd
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hS0 : 0 ≤ S := le_min (by positivity) Real.pi_pos.le
  have hSπ : S ≤ Real.pi := min_le_right _ _
  have hlog_ge1 : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  have h1_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₁ s ≤ 33 / 10 := by
    intro s hs
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h0 := h0_cap s hs
    have hd' := (abs_le.mp (hdiff s hs)).2
    have hrs : r * s ≤ (1 / 100 : ℝ) * 3.15 :=
      mul_le_mul hr1 (hs.2.trans hpi.le) hs.1.le (by norm_num)
    linarith
  have h1_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₁ s ≤ 3 * s := by
    intro s hs
    have h0 := h0_cone s hs
    have hd' := (abs_le.mp (hdiff s hs)).2
    nlinarith [hs.1]
  have hd_mem : d ∈ Ioc (0 : ℝ) Real.pi := ⟨hd, hdπ⟩
  have hI0 : IntervalIntegrable (fun s => H s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s))) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG₀ hH ⟨hd.le, hdπ⟩ (h0_nn d hd_mem) hM h0_nn h0_cap h0_cone hHb
  have hI1 : IntervalIntegrable (fun s => H s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s))) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG₁ hH ⟨hd.le, hdπ⟩ (h1_nn d hd_mem) hM h1_nn h1_cap h1_cone hHb
  have hS0_id : IntervalIntegrable (fun s => s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s))) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG₀ measurable_id ⟨hd.le, hdπ⟩ (h0_nn d hd_mem) zero_le_one
      h0_nn h0_cap h0_cone (fun s hs => by rw [abs_of_pos hs.1, one_mul])
  have hS1_id : IntervalIntegrable (fun s => s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s))) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG₁ measurable_id ⟨hd.le, hdπ⟩ (h1_nn d hd_mem) zero_le_one
      h1_nn h1_cap h1_cone (fun s hs => by rw [abs_of_pos hs.1, one_mul])
  have hmK0 : Measurable (fun s => kernelCorrected d (G₀ d) s (G₀ s)) := measurable_corrected_phase d (G₀ d) hG₀
  have hmK1 : Measurable (fun s => kernelCorrected d (G₁ d) s (G₁ s)) := measurable_corrected_phase d (G₁ d) hG₁
  let fA : ℝ → ℝ := fun s => s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)|)
  let fB : ℝ → ℝ := fun s => s * (|Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)|)
  have hfA_int : IntervalIntegrable fA volume 0 Real.pi := by
    have hdom : IntervalIntegrable (fun s => |s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s))| +
        Real.exp (16 / 5) * |s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s))|) volume 0 Real.pi :=
      hS1_id.abs.add (hS0_id.abs.const_mul _)
    have hm : Measurable fA :=
      measurable_id.mul ((Real.continuous_exp.measurable.comp hG₁.neg).mul (continuous_abs.measurable.comp (hmK1.sub hmK0)))
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 Real.pi), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hs
    dsimp only [fA]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1.le (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))]
    have htri := abs_sub (kernelCorrected d (G₁ d) s (G₁ s)) (kernelCorrected d (G₀ d) s (G₀ s))
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (Real.exp_pos (-(G₁ s))).le) hs.1.le
    have he1 : s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s)|) =
        |s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s))| := by
      rw [abs_mul, abs_of_pos hs.1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_ratio : Real.exp (-(G₁ s)) ≤ Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [h1_nn s hs, h0_cap s hs])
    have he2 : s * (Real.exp (-(G₁ s)) * |kernelCorrected d (G₀ d) s (G₀ s)|) ≤
        Real.exp (16 / 5) * |s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s))| := by
      rw [abs_mul, abs_of_pos hs.1, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp_ratio (abs_nonneg (kernelCorrected d (G₀ d) s (G₀ s)))) hs.1.le
      linarith
    linarith
  have hfB_int : IntervalIntegrable fB volume 0 Real.pi := by
    have hdom : IntervalIntegrable (fun s => (2 * Real.exp (16 / 5)) *
        |s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s))|) volume 0 Real.pi :=
      hS0_id.abs.const_mul _
    have hm : Measurable fB :=
      measurable_id.mul ((continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp hG₁.neg).sub
        (Real.continuous_exp.measurable.comp hG₀.neg))).mul (continuous_abs.measurable.comp hmK0))
    refine hdom.mono_fun' hm.aestronglyMeasurable ?_
    show ∀ᵐ s ∂volume.restrict (uIoc 0 Real.pi), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hs
    dsimp only [fB]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1.le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
    have hle1 : Real.exp (-(G₁ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h1_nn s hs])
    have hle0 : Real.exp (-(G₀ s)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [h0_nn s hs])
    have hdiff_e : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ 2 * Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
      have h2 : |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.exp_pos (-(G₁ s)), hle0], by linarith [Real.exp_pos (-(G₀ s)), hle1]⟩
      have hge1 : 1 ≤ Real.exp (16 / 5) * Real.exp (-(G₀ s)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [h0_cap s hs])
      linarith
    rw [abs_mul, abs_of_pos hs.1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdiff_e (abs_nonneg (kernelCorrected d (G₀ d) s (G₀ s)))) hs.1.le
    linarith
  have hdiff_eq : sourceDerivativeRow G₁ H d (G₁ d) - sourceDerivativeRow G₀ H d (G₀ d) =
      (1 / (4 * Real.pi * d ^ 2 * L)) *
        (∫ s in (0 : ℝ)..Real.pi,
          (H s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s)) -
           H s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s)))) := by
    unfold sourceDerivativeRow
    rw [intervalIntegral.integral_sub hI1 hI0]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * d ^ 2 * L))]
  have habs_le : |∫ s in (0 : ℝ)..Real.pi,
        (H s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s)) -
         H s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s)))| ≤
      M * ((∫ s in (0 : ℝ)..Real.pi, fA s) + (∫ s in (0 : ℝ)..Real.pi, fB s)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    rw [← intervalIntegral.integral_add hfA_int hfB_int, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    refine integral_mono_ae (hI1.sub hI0).abs.1 ((hfA_int.add hfB_int).const_mul M).1 ?_
    show ∀ᵐ s ∂volume.restrict (Ioc 0 Real.pi), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    dsimp only
    have hsplit : H s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s)) -
        H s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s)) =
        H s * (Real.exp (-(G₁ s)) * (kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)) +
          (Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))) * kernelCorrected d (G₀ d) s (G₀ s)) := by ring
    rw [hsplit, abs_mul]
    have htri : |Real.exp (-(G₁ s)) * (kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)) +
        (Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))) * kernelCorrected d (G₀ d) s (G₀ s)| ≤
        Real.exp (-(G₁ s)) * |kernelCorrected d (G₁ d) s (G₁ s) - kernelCorrected d (G₀ d) s (G₀ s)| +
        |Real.exp (-(G₁ s)) - Real.exp (-(G₀ s))| * |kernelCorrected d (G₀ d) s (G₀ s)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    have hmul := mul_le_mul (hHb s hs) htri (abs_nonneg _) (mul_nonneg hM hs.1.le)
    refine hmul.trans_eq ?_
    dsimp only [fA, fB]; ring
  have hmain : (1 / (4 * Real.pi * d ^ 2 * L)) *
      |∫ s in (0 : ℝ)..Real.pi,
        (H s * (Real.exp (-(G₁ s)) * kernelCorrected d (G₁ d) s (G₁ s)) -
         H s * (Real.exp (-(G₀ s)) * kernelCorrected d (G₀ d) s (G₀ s)))| ≤
      M * ((1 / (4 * Real.pi * d ^ 2 * L)) * (∫ s in (0 : ℝ)..Real.pi, fA s) +
           (1 / (4 * Real.pi * d ^ 2 * L)) * (∫ s in (0 : ℝ)..Real.pi, fB s)) := by
    have h := mul_le_mul_of_nonneg_left habs_le (by positivity : 0 ≤ 1 / (4 * Real.pi * d ^ 2 * L))
    linarith
  obtain ⟨_, hN2, _, hN4⟩ := near_boundary_integrals_wide hG₀ hG₁ hd hdπ hr0 hr1 h0_nn h0_cone h0_cap h1_nn hdiff
  have hsum_bound : (1 / (4 * Real.pi * d ^ 2 * L)) * (∫ s in (0 : ℝ)..Real.pi, fA s) +
      (1 / (4 * Real.pi * d ^ 2 * L)) * (∫ s in (0 : ℝ)..Real.pi, fB s) ≤
      517 * r * (1 - Real.log r) := by
    have hlog_r : r ≤ r * (1 - Real.log r) := by nlinarith [hr0, hlog_ge1]
    by_cases h4d : 4 * d ≤ Real.pi
    · have hSeq : S = 4 * d := min_eq_left h4d
      obtain ⟨_, _, hF3, hF4⟩ := far_boundary_integrals_wide hG₀ hG₁ hd h4d hr0 hr1 h0_nn h0_cone h0_cap h1_nn hdiff
      have hfA_split : (∫ s in (0 : ℝ)..Real.pi, fA s) =
          (∫ s in (0 : ℝ)..S, fA s) + (∫ s in (4 * d)..Real.pi, fA s) := by
        rw [hSeq]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hfA_int.mono_set (by rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right h4d))
          (hfA_int.mono_set (by rw [uIcc_of_le h4d, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left (by positivity)))).symm
      have hfB_split : (∫ s in (0 : ℝ)..Real.pi, fB s) =
          (∫ s in (0 : ℝ)..S, fB s) + (∫ s in (4 * d)..Real.pi, fB s) := by
        rw [hSeq]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hfB_int.mono_set (by rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right h4d))
          (hfB_int.mono_set (by rw [uIcc_of_le h4d, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left (by positivity)))).symm
      rw [hfA_split, hfB_split]
      linarith only [hN2, hN4, hF3, hF4, hlog_r]
    · have hSeq : min (4 * d) Real.pi = Real.pi := min_eq_right (le_of_not_ge h4d)
      rw [hSeq] at hN2 hN4
      dsimp only [L, fA, fB]
      linarith only [hN2, hN4, hlog_r, hr0]
  have hMmul := mul_le_mul_of_nonneg_left hsum_bound hM
  linarith only [hmain, hMmul]

/-- Combined pointwise wide-cone principal boundary-operator difference (`thm:moduli`(i), `m = 2`):
`|(continuousSourceRow G₁ (sourceDirection h) d - continuousNormalizedMultiplier G₁ d * h d) -
  (continuousSourceRow G₀ (sourceDirection h) d - continuousNormalizedMultiplier G₀ d * h d)|
  ≤ 650 * r * (1 - Real.log r) * ‖h‖`. -/
theorem wide_cone_principal_pointwise_le {G₀ G₁ : ℝ → ℝ} {r : ℝ}
    (hG₀ : Measurable G₀) (hG₁ : Measurable G₁)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (h0_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₀ s)
    (h0_cone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 2 * s)
    (h0_cap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G₀ s ≤ 16 / 5)
    (h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s)
    (hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ r * s)
    (h : WeightedBanach) (d : PhaseInterval) :
    |(continuousSourceRow G₁ (sourceDirection h) d - continuousNormalizedMultiplier G₁ d * h.1 d) -
     (continuousSourceRow G₀ (sourceDirection h) d - continuousNormalizedMultiplier G₀ d * h.1 d)| ≤
      650 * r * (1 - Real.log r) * ‖h‖ := by
  have hlog_ge1 : 1 ≤ 1 - Real.log r := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
    linarith
  by_cases hd0 : (d : ℝ) = 0
  · have hdz : d = zeroPhase := Subtype.ext hd0
    subst hdz
    have hh0 : h.1 zeroPhase = 0 := h.2
    have hsrc0 : continuousSourceRow G₁ (sourceDirection h) zeroPhase = 0 := by
      simp [continuousSourceRow, zeroPhase]
    have hsrc1 : continuousSourceRow G₀ (sourceDirection h) zeroPhase = 0 := by
      simp [continuousSourceRow, zeroPhase]
    rw [hsrc0, hsrc1, hh0]
    norm_num
    positivity
  · have hd : 0 < (d : ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hd0)
    simp only [continuousSourceRow, continuousNormalizedMultiplier, if_neg hd0]
    have hrearr : (sourceDerivativeRow G₁ (sourceDirection h) d (G₁ d) -
        boundaryMultiplier G₁ d (G₁ d) / (d * endpointWeight d) * h.1 d) -
        (sourceDerivativeRow G₀ (sourceDirection h) d (G₀ d) -
        boundaryMultiplier G₀ d (G₀ d) / (d * endpointWeight d) * h.1 d) =
        (sourceDerivativeRow G₁ (sourceDirection h) d (G₁ d) -
         sourceDerivativeRow G₀ (sourceDirection h) d (G₀ d)) -
        (boundaryMultiplier G₁ d (G₁ d) / (d * endpointWeight d) -
         boundaryMultiplier G₀ d (G₀ d) / (d * endpointWeight d)) * h.1 d := by ring
    rw [hrearr]
    have htri := abs_sub
      (sourceDerivativeRow G₁ (sourceDirection h) d (G₁ d) -
       sourceDerivativeRow G₀ (sourceDirection h) d (G₀ d))
      ((boundaryMultiplier G₁ d (G₁ d) / (d * endpointWeight d) -
        boundaryMultiplier G₀ d (G₀ d) / (d * endpointWeight d)) * h.1 d)
    have hsrc := wide_cone_source_diff_le hG₀ hG₁
      (extendedPerturbation_continuous (weightedBanachEquiv h)).measurable
      hd d.2.2 hr0 hr1 (norm_nonneg h) h0_nn h0_cone h0_cap h1_nn hdiff
      (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le)
    have hmul := wide_cone_multiplier_diff_le hG₀ hG₁ hd d.2.2 hr0 hr1 h0_nn h0_cone h0_cap h1_nn hdiff
    have hhd : |h.1 d| ≤ ‖h‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h.1 d
    have hm2 : |(boundaryMultiplier G₁ d (G₁ d) / (d * endpointWeight d) -
        boundaryMultiplier G₀ d (G₀ d) / (d * endpointWeight d)) * h.1 d| ≤
        110 * r * (1 - Real.log r) * ‖h‖ := by
      rw [abs_mul]
      exact mul_le_mul hmul hhd (abs_nonneg _) (by positivity)
    have hpos : 0 ≤ r * (1 - Real.log r) * ‖h‖ := by positivity
    linarith only [htri, hsrc, hm2, hpos]

#print axioms oldCenter_wide_cone
#print axioms wide_cone_multiplier_diff_le
#print axioms wide_cone_source_diff_le
#print axioms wide_cone_principal_pointwise_le
end VortexM2
