import VortexM2.CornerChart

/-!
# General `m`-Fold Right-Angle Vortex Patch Geometry (`m ≥ 2`, Pure 3 Axioms)

Generalizes `Geometry.lean` and `CornerChart.lean` from `m = 2` to EVERY integer `m ≥ 2`:
- `phaseM m z := Real.arccos ((z ^ m).re) ∈ [0, π]`
- `patchRadiusM m G z := Real.exp (-(G (phaseM m (direction z))) / m)`
- `patchM m G := {z : ℂ | ‖z‖ < patchRadiusM m G z}`

Key results proved in pure 3 axioms (`[propext, Classical.choice, Quot.sound]`):
1. Exact agreement at `m = 2`: `patchM 2 G = patch G`.
2. Openness, star-convexity, contractibility (simple connectivity), unit-ball inclusion,
   closure, and frontier characterization of `patchM m G`.
3. Exact `m`-fold rotational symmetry: `∀ a : ℂ, HasRotation (patchM m G) a ↔ a ^ m = 1`.
4. Exact 90° right-angle corner at EVERY `m`-th root of unity `ζ` (`ζ ^ m = 1`):
   - `ζ ∈ frontier (patchM m G)`
   - `a + |b| < 0 → ∀ᶠ t in 𝓝[>] 0, ζ * polarRay a b t ∈ patchM m G`
   - `0 < a + |b| → ∀ᶠ t in 𝓝[>] 0, ζ * polarRay a b t ∉ patchM m G`.
-/

open Set Filter Topology
namespace VortexM2
noncomputable section

/-! ### 1. General `m`-fold phase and patch definitions -/

def phaseM (m : ℕ) (z : ℂ) : ℝ := Real.arccos ((z ^ m).re)

theorem phaseM_nonneg (m : ℕ) (z : ℂ) : 0 ≤ phaseM m z :=
  Real.arccos_nonneg _

theorem phaseM_le_pi (m : ℕ) (z : ℂ) : phaseM m z ≤ Real.pi :=
  Real.arccos_le_pi _

theorem phaseM_continuous (m : ℕ) : Continuous (phaseM m) :=
  Real.continuous_arccos.comp (Complex.continuous_re.comp (continuous_pow m))

theorem phaseM_mul_root {m : ℕ} {a : ℂ} (ha : a ^ m = 1) (z : ℂ) :
    phaseM m (a * z) = phaseM m z := by
  simp [phaseM, mul_pow, ha]

theorem phaseM_polar {m : ℕ} {θ : ℝ} (hθ : (m : ℝ) * |θ| ≤ Real.pi) :
    phaseM m (polarUnit θ) = (m : ℝ) * |θ| := by
  have hpow : (polarUnit θ) ^ m = polarUnit ((m : ℝ) * θ) := by
    clear hθ
    induction m with
    | zero =>
      apply Complex.ext <;> simp [polarUnit]
    | succ k ih =>
      rw [pow_succ, ih]
      push_cast
      rw [add_mul, one_mul]
      apply Complex.ext
      · simp only [polarUnit, Complex.mul_re, Real.cos_add]
      · simp only [polarUnit, Complex.mul_im, Real.sin_add]; ring
  have hre : ((polarUnit θ) ^ m).re = Real.cos ((m : ℝ) * |θ|) := by
    rw [hpow]
    change Real.cos ((m : ℝ) * θ) = Real.cos ((m : ℝ) * |θ|)
    rcases le_total 0 θ with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, mul_neg, Real.cos_neg]
  unfold phaseM
  rw [hre, Real.arccos_cos (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg θ)) hθ]

theorem phaseM_zero_iff {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    phaseM m z = 0 ↔ z ^ m = 1 := by
  constructor
  · intro h
    have hre : 1 ≤ (z ^ m).re := Real.arccos_eq_zero.mp h
    have hnorm : ‖z ^ m‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hsq := Complex.normSq_eq_norm_sq (z ^ m)
    rw [hnorm, one_pow] at hsq
    have hsq' : (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = 1 := by
      simpa [Complex.normSq_apply] using hsq
    have hre_eq : (z ^ m).re = 1 := by nlinarith [sq_nonneg (z ^ m).im, sq_nonneg ((z ^ m).re - 1)]
    have him_eq : (z ^ m).im = 0 := by nlinarith [sq_nonneg (z ^ m).im, hre_eq]
    apply Complex.ext <;> simp [hre_eq, him_eq]
  · intro h
    simp [phaseM, h]

theorem phaseM_two_eq_phase {z : ℂ} (hz : ‖z‖ = 1) : phaseM 2 z = phase z := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hre2 : (z ^ 2).re = 2 * |z.re| ^ 2 - 1 := by
    rw [sq, Complex.mul_re, sq_abs]
    nlinarith
  have habs_le : |z.re| ≤ 1 := by
    have h : |z.re| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg z.im]
    nlinarith [abs_nonneg z.re]
  set θ := Real.arccos |z.re| with hθ_def
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hcos : Real.cos θ = |z.re| := Real.cos_arccos (by linarith [abs_nonneg z.re]) habs_le
  have hcos2 : Real.cos (2 * θ) = (z ^ 2).re := by
    rw [Real.cos_two_mul, hcos, hre2]
  unfold phaseM phase
  rw [← hcos2, Real.arccos_cos (by linarith) (by linarith)]

/-! ### 2. General `m`-fold patch radius, patch set, openness, contractibility, and frontier -/

def patchRadiusM (m : ℕ) (G : ℝ → ℝ) (z : ℂ) : ℝ :=
  Real.exp (-(G (phaseM m (direction z))) / (m : ℝ))

def patchM (m : ℕ) (G : ℝ → ℝ) : Set ℂ := {z | ‖z‖ < patchRadiusM m G z}

theorem patchRadiusM_pos (m : ℕ) (G : ℝ → ℝ) (z : ℂ) : 0 < patchRadiusM m G z :=
  Real.exp_pos _

theorem patchM_two_eq_patch (G : ℝ → ℝ) : patchM 2 G = patch G := by
  ext z
  by_cases hz : z = 0
  · subst hz
    simp only [patchM, patch, mem_setOf_eq, norm_zero, patchRadiusM, patchRadius,
      Nat.cast_ofNat, Real.exp_pos]
  · have hd : ‖direction z‖ = 1 := direction_norm_one hz
    simp only [patchM, patch, mem_setOf_eq, patchRadiusM, patchRadius, Nat.cast_ofNat,
      phaseM_two_eq_phase hd]

theorem origin_mem_patchM (m : ℕ) (G : ℝ → ℝ) : (0 : ℂ) ∈ patchM m G := by
  change ‖(0 : ℂ)‖ < Real.exp _
  simpa using Real.exp_pos _

theorem patchRadiusM_contAt {m : ℕ} {G : ℝ → ℝ} (hG : Continuous G) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (patchRadiusM m G) z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have hd : ContinuousAt direction z := continuousAt_id.div
    ((Complex.continuous_ofReal.comp continuous_norm).continuousAt) hn
  have hs : Continuous fun x : ℝ => Real.exp (-(G x) / (m : ℝ)) :=
    Real.continuous_exp.comp (hG.neg.div_const (m : ℝ))
  exact hs.continuousAt.comp ((phaseM_continuous m).continuousAt.comp hd)

theorem patchM_isOpen {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) :
    IsOpen (patchM m G) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z = 0
  · subst z
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).bddAbove_image hG.continuousOn
    apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 (Real.exp_pos (-M / (m : ℝ))))
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hGw : G (phaseM m (direction w)) ≤ M :=
      hM (mem_image_of_mem G ⟨phaseM_nonneg m _, phaseM_le_pi m _⟩)
    exact lt_of_lt_of_le hw (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hmR.le))
  · exact continuous_norm.continuousAt.eventually_lt (patchRadiusM_contAt hG h) hz

theorem patchM_radial_segment {m : ℕ} {G : ℝ → ℝ} {z : ℂ} (hz : z ∈ patchM m G)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t : ℂ) * z ∈ patchM m G := by
  rcases eq_or_lt_of_le h0 with ht | ht
  · simpa [← ht] using origin_mem_patchM m G
  · change ‖(t : ℂ) * z‖ < patchRadiusM m G ((t : ℂ) * z)
    rw [patchRadiusM, direction_positive_mul ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) h1)
      (show ‖z‖ < patchRadiusM m G z from hz)

theorem patchM_starConvex (m : ℕ) (G : ℝ → ℝ) : StarConvex ℝ (0 : ℂ) (patchM m G) := by
  intro z hz a b _ha hb hab
  simpa [Complex.real_smul] using
    (patchM_radial_segment hz hb (show b ≤ 1 by linarith))

theorem patchM_contractible (m : ℕ) (G : ℝ → ℝ) : ContractibleSpace (patchM m G) :=
  (patchM_starConvex m G).contractibleSpace ⟨0, origin_mem_patchM m G⟩

theorem patchM_closure_eq {m : ℕ} {G : ℝ → ℝ} (hG : Continuous G) :
    closure (patchM m G) = {z | ‖z‖ ≤ patchRadiusM m G z} := by
  ext z
  constructor
  · intro hcl
    by_cases hz : z = 0
    · subst z
      exact le_of_lt (show ‖(0 : ℂ)‖ < patchRadiusM m G 0 from origin_mem_patchM m G)
    · change ‖z‖ ≤ patchRadiusM m G z
      by_contra! h
      have hev := (patchRadiusM_contAt hG hz).eventually_lt continuous_norm.continuousAt h
      exact (mem_closure_iff_frequently.mp hcl)
        (hev.mono fun w hw hw' => (not_lt_of_ge (le_of_lt hw)) (show ‖w‖ < patchRadiusM m G w from hw'))
  · intro hz
    by_cases h0 : z = 0
    · subst z
      exact subset_closure (origin_mem_patchM m G)
    · let f : ℝ → ℂ := fun t => (t : ℂ) * z
      have hf : Continuous f := Complex.continuous_ofReal.mul continuous_const
      have hI : (1 : ℝ) ∈ closure (Ioo 0 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_rfl⟩
      have hImg : f '' Ioo 0 1 ⊆ patchM m G := by
        rintro _ ⟨t, ht, rfl⟩
        change ‖(t : ℂ) * z‖ < patchRadiusM m G ((t : ℂ) * z)
        rw [patchRadiusM, direction_positive_mul ht.1, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht.1]
        exact lt_of_lt_of_le (mul_lt_of_lt_one_left (norm_pos_iff.mpr h0) ht.2) hz
      have hF := closure_mono hImg (image_closure_subset_closure_image hf (mem_image_of_mem f hI))
      simpa [f] using hF

theorem patchM_frontier_eq {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) :
    frontier (patchM m G) = {z | ‖z‖ = patchRadiusM m G z} := by
  rw [frontier, (patchM_isOpen hm hG).interior_eq, patchM_closure_eq hG]
  ext z
  change (‖z‖ ≤ patchRadiusM m G z ∧ ¬ ‖z‖ < patchRadiusM m G z) ↔ _
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, not_lt_of_ge h.ge⟩⟩

theorem patchM_subset_unit_ball {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ}
    (h0 : G 0 = 0) (hpos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) :
    patchM m G ⊆ Metric.ball 0 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  intro z hz
  have hp := phaseM_nonneg m (direction z)
  have hg : 0 ≤ G (phaseM m (direction z)) := by
    rcases eq_or_lt_of_le hp with hh | hh
    · rw [← hh, h0]
    · exact (hpos _ hh (phaseM_le_pi m _)).le
  have hR : patchRadiusM m G z ≤ 1 := by
    simpa [patchRadiusM] using Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hmR.le)
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le (show ‖z‖ < patchRadiusM m G z from hz) hR

/-! ### 3. Exact `m`-fold rotational symmetry and all `m` corners on the frontier -/

theorem direction_mul_unit {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    direction (a * z) = a * direction z := by
  simp only [direction, norm_mul, ha, one_mul, mul_div_assoc]

theorem norm_eq_one_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) {a : ℂ} (ha : a ^ m = 1) :
    ‖a‖ = 1 := by
  have hpow : ‖a‖ ^ m = 1 := by rw [← norm_pow, ha, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ‖a‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg a) (by omega)
    rw [one_pow] at h1; linarith
  · have h1 : (1 : ℝ) ^ m < ‖a‖ ^ m := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [one_pow] at h1; linarith

theorem patchM_exact_mfold {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) (h0 : G 0 = 0)
    (hpos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) :
    ∀ a : ℂ, HasRotation (patchM m G) a ↔ a ^ m = 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  intro a
  constructor
  · intro ha
    have hOne : (1 : ℂ) ∈ closure (patchM m G) := by
      rw [patchM_closure_eq hG]
      have hp : phaseM m (1 : ℂ) = 0 := by simp [phaseM]
      change ‖(1 : ℂ)‖ ≤ patchRadiusM m G 1
      simp [patchRadiusM, direction_unit (by simp : ‖(1 : ℂ)‖ = 1), hp, h0]
    have hs : (fun w : ℂ => a * w) '' patchM m G ⊆ patchM m G := by
      rintro _ ⟨w, hw, rfl⟩
      exact (ha.2 w).mp hw
    have hc : Continuous (fun w : ℂ => a * w) := continuous_const.mul continuous_id
    have hcl : a ∈ closure (patchM m G) := by
      simpa only [mul_one] using
        closure_mono hs (image_closure_subset_closure_image hc (mem_image_of_mem _ hOne))
    rw [patchM_closure_eq hG] at hcl
    change ‖a‖ ≤ patchRadiusM m G a at hcl
    rw [ha.1, patchRadiusM, direction_unit ha.1, ← Real.exp_zero] at hcl
    have hg := Real.exp_le_exp.mp hcl
    apply (phaseM_zero_iff ha.1).mp
    by_contra h
    have hq := hpos _ (lt_of_le_of_ne (phaseM_nonneg m a) (Ne.symm h)) (phaseM_le_pi m a)
    have hneg : -(G (phaseM m a)) / (m : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) hmR
    linarith
  · intro ha
    have hnorm : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one hm ha
    refine ⟨hnorm, fun z => ?_⟩
    simp only [patchM, mem_setOf_eq, patchRadiusM, norm_mul, hnorm, one_mul,
      direction_mul_unit hnorm, phaseM_mul_root ha]

theorem cornerM_mem_frontier {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : G 0 = 0) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    ζ ∈ frontier (patchM m G) := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hm hζ
  rw [patchM_frontier_eq hm hG]
  change ‖ζ‖ = patchRadiusM m G ζ
  rw [hnorm, patchRadiusM, direction_unit hnorm, (phaseM_zero_iff hnorm).mpr hζ, h0]
  simp

/-! ### 4. Exact 90° corner chart at EVERY `m`-th root of unity (`m ≥ 1`) -/

def cornerRadiusM (m : ℕ) (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(G ((m : ℝ) * t)) / (m : ℝ))

theorem cornerRadiusM_deriv {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) :
    HasDerivWithinAt (cornerRadiusM m G) (-1) (Ici 0) 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hl : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (m : ℝ)
  have hm_map : MapsTo (fun t : ℝ => (m : ℝ) * t) (Ici 0) (Ici 0) :=
    fun t ht => show 0 ≤ (m : ℝ) * t from mul_nonneg (Nat.cast_nonneg m) (show 0 ≤ t from ht)
  have hg : HasDerivWithinAt (fun t => G ((m : ℝ) * t)) (m : ℝ) (Ici 0) 0 := by
    have hd' : HasDerivWithinAt G 1 (Ici 0) ((m : ℝ) * (0 : ℝ)) := by simpa using hd
    simpa [Function.comp_def] using hd'.comp 0 hl.hasDerivWithinAt hm_map
  have hh := (hg.neg.div_const (m : ℝ)).exp
  have hsimp : -(m : ℝ) / (m : ℝ) = -1 := by field_simp
  rw [mul_zero, h0, neg_zero, zero_div, Real.exp_zero, one_mul, hsimp] at hh
  exact hh

theorem scaledPolar_mem_patchM_iff {m : ℕ} {G : ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hθ : (m : ℝ) * |θ| ≤ Real.pi) :
    (r : ℂ) * polarUnit θ ∈ patchM m G ↔ r < cornerRadiusM m G |θ| := by
  change ‖(r : ℂ) * polarUnit θ‖ < patchRadiusM m G ((r : ℂ) * polarUnit θ) ↔ _
  have hφ : phaseM m (polarUnit θ) = (m : ℝ) * |θ| := phaseM_polar hθ
  rw [patchRadiusM, direction_positive_mul hr, direction_unit (polarUnit_norm _),
    hφ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, polarUnit_norm, mul_one]
  rfl

theorem eventually_polarRay_comparisonM {m : ℕ} (G : ℝ → ℝ) (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      polarRay a b t ∈ patchM m G ↔ 0 < cornerRadiusM m G (|b| * t) - (1 + a * t) := by
  have ha0 : ContinuousAt (fun t : ℝ => 1 + a * t) 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  have hb0 : ContinuousAt (fun t : ℝ => (m : ℝ) * |b * t|) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).abs)).continuousAt
  have hA : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + a * t :=
    continuousAt_const.eventually_lt ha0 (by norm_num)
  have hB : ∀ᶠ t : ℝ in 𝓝 0, (m : ℝ) * |b * t| < Real.pi :=
    hb0.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  filter_upwards [hA.filter_mono nhdsWithin_le_nhds,
    hB.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ha hb ht
  have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
  have habs : |b * t| = |b| * t := by rw [abs_mul, abs_of_nonneg ht']
  have hθ : (m : ℝ) * |b * t| ≤ Real.pi := le_of_lt hb
  rw [polarRay, scaledPolar_mem_patchM_iff ha hθ, habs, sub_pos]

theorem radialGapM_deriv {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) (a b : ℝ) :
    HasDerivWithinAt (fun t : ℝ => cornerRadiusM m G (|b| * t) - (1 + a * t))
      (-|b| - a) (Ici 0) 0 := by
  have hl : HasDerivAt (fun t : ℝ => |b| * t) |b| 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul |b|
  have hm_map : MapsTo (fun t : ℝ => |b| * t) (Ici 0) (Ici 0) :=
    fun t ht => show 0 ≤ |b| * t from mul_nonneg (abs_nonneg _) (show 0 ≤ t from ht)
  have hr' : HasDerivWithinAt (cornerRadiusM m G) (-1) (Ici 0) (|b| * 0) := by
    simpa using cornerRadiusM_deriv hm h0 hd
  have hr := hr'.comp 0 hl.hasDerivWithinAt hm_map
  have ha : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1
  simpa [Function.comp_def] using hr.sub ha.hasDerivWithinAt

/-- Exact 90° interior sector at EVERY `m`-th root of unity `ζ` (`ζ ^ m = 1`):
whenever `a + |b| < 0`, the rotated ray `ζ * polarRay a b t` lies inside `patchM m G` for small `t > 0`. -/
theorem cornerM_ray_interior {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) {ζ : ℂ} (hζ : ζ ^ m = 1)
    {a b : ℝ} (h : a + |b| < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ * polarRay a b t ∈ patchM m G := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hm hζ
  have hrot : ∀ z : ℂ, z ∈ patchM m G ↔ ζ * z ∈ patchM m G := fun z => by
    simp only [patchM, mem_setOf_eq, patchRadiusM, norm_mul, hnorm, one_mul,
      direction_mul_unit hnorm, phaseM_mul_root hζ]
  let g : ℝ → ℝ := fun t => cornerRadiusM m G (|b| * t) - (1 + a * t)
  have hg0 : g 0 = 0 := by simp [g, cornerRadiusM, h0]
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (-|b| - a)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (radialGapM_deriv hm h0 hd a b)).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} by
        intro x hx; exact ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)), ne_of_gt (mem_Ioi.mp hx)⟩))
  have hpos_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t / t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds (by linarith))] with t ht
    simpa [slope_def_field, hg0] using ht
  filter_upwards [eventually_polarRay_comparisonM G a b, hpos_slope, self_mem_nhdsWithin] with t hcmp hgt ht
  rw [← hrot]
  rw [hcmp]
  have ht0 : 0 < t := ht
  have := mul_pos hgt ht0
  rwa [div_mul_cancel₀ _ ht0.ne'] at this

/-- Exact 90° exterior sector at EVERY `m`-th root of unity `ζ` (`ζ ^ m = 1`):
whenever `0 < a + |b|`, the rotated ray `ζ * polarRay a b t` lies outside `patchM m G` for small `t > 0`. -/
theorem cornerM_ray_exterior {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) {ζ : ℂ} (hζ : ζ ^ m = 1)
    {a b : ℝ} (h : 0 < a + |b|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ * polarRay a b t ∉ patchM m G := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hm hζ
  have hrot : ∀ z : ℂ, z ∈ patchM m G ↔ ζ * z ∈ patchM m G := fun z => by
    simp only [patchM, mem_setOf_eq, patchRadiusM, norm_mul, hnorm, one_mul,
      direction_mul_unit hnorm, phaseM_mul_root hζ]
  let g : ℝ → ℝ := fun t => cornerRadiusM m G (|b| * t) - (1 + a * t)
  have hg0 : g 0 = 0 := by simp [g, cornerRadiusM, h0]
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (-|b| - a)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (radialGapM_deriv hm h0 hd a b)).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} by
        intro x hx; exact ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)), ne_of_gt (mem_Ioi.mp hx)⟩))
  have hneg_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, g t / t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds (by linarith))] with t ht
    simpa [slope_def_field, hg0] using ht
  filter_upwards [eventually_polarRay_comparisonM G a b, hneg_slope, self_mem_nhdsWithin] with t hcmp hlt ht
  rw [← hrot]
  rw [hcmp]
  have ht0 : 0 < t := ht
  have hmul : g t < 0 := by
    have := mul_neg_of_neg_of_pos hlt ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at this
  exact not_lt_of_ge hmul.le

end
#print axioms patchM_two_eq_patch
#print axioms patchM_isOpen
#print axioms patchM_contractible
#print axioms patchM_subset_unit_ball
#print axioms patchM_exact_mfold
#print axioms cornerM_mem_frontier
#print axioms cornerM_ray_interior
#print axioms cornerM_ray_exterior
end VortexM2
