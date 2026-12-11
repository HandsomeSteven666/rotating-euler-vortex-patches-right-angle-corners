import VortexM2.MfoldStreamSymmetry
import VortexM2.VerifiedFrontierC1

/-!
# General `m`-Fold Off-Corner `C¹` Frontier Regularity (`m ≥ 2`, Pure 3 Axioms)

Eliminates `hC1` (`∀ z ∈ frontier (patchM m G), z ^ m ≠ 1 → RegularC1FrontierAt (patchM m G) z`)
for EVERY integer `m ≥ 2` by proving it directly via the implicit function theorem
(`ScalarZeroGraph.scalarZeroGraph_contDiffAt`) + radial immersion (`radial_chart_derivative`) from:
1. The 1D fundamental-sector boundary equation `∀ d ∈ (0, π], mfoldPolarStream m G Ω (d, G d) = 0`;
2. Vertical nondegeneracy `∀ d ∈ (0, π], fderiv ℝ (mfoldPolarStream m G Ω) (d, G d) (0, 1) ≠ 0`.
-/

open Set MeasureTheory Filter Topology
namespace VortexM2
noncomputable section

/-! ### 1. `C¹` regularity of `mfoldStream` and `mfoldPolarStream` for every `m ≥ 1` -/

theorem mfoldStream_contDiff_one {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ) :
    ContDiff ℝ 1 (mfoldStream m G Ω) := by
  apply contDiff_one_iff_fderiv.2
  refine ⟨fun z => (mfoldStream_hasFDerivAt hm hG hB Ω z).differentiableAt, ?_⟩
  have heq : fderiv ℝ (mfoldStream m G Ω) = mfoldStreamDerivative m G Ω :=
    funext (fun z => (mfoldStream_hasFDerivAt hm hG hB Ω z).fderiv)
  rw [heq]
  have hs : Continuous streamDotCLM := by unfold streamDotCLM; fun_prop
  exact ((patchLogGradient_continuous (patchM_isOpen hm hG).measurableSet hB).const_smul
    (1 / (2 * Real.pi))).sub (hs.const_smul Ω)

theorem polarUnit_contDiff_one : ContDiff ℝ 1 polarUnit := by
  have hC := Complex.ofRealCLM.contDiff (n := 1)
  have H := (hC.comp Real.contDiff_cos).add
    ((hC.comp Real.contDiff_sin).mul (contDiff_const (c := Complex.I)))
  have heq : polarUnit = (fun s : ℝ => (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I) := by
    funext s
    apply Complex.ext <;> simp only [polarUnit, Function.comp_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [heq]
  exact H

theorem mfoldPolarPoint_contDiff_one (m : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => mfoldPolarPoint m p.1 p.2) := by
  unfold mfoldPolarPoint
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (Real.exp (-(p.2 / (m : ℝ))) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ((contDiff_snd.div_const (m : ℝ)).neg))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => polarUnit (p.1 / (m : ℝ))) :=
    polarUnit_contDiff_one.comp (contDiff_fst.div_const (m : ℝ))
  exact h1.mul h2

theorem mfoldPolarStream_contDiff_one {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ) :
    ContDiff ℝ 1 (mfoldPolarStream m G Ω) :=
  ((mfoldStream_contDiff_one hm hG hB Ω).comp (mfoldPolarPoint_contDiff_one m)).sub contDiff_const

/-! ### 2. `C¹` regularity of `seamProfile G` on `(0, 2π)` via `ScalarZeroGraph` -/

theorem mfold_seamProfile_continuous {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (seamProfile G) := by
  unfold seamProfile
  exact hG.comp (continuous_id.min (continuous_const.sub continuous_id))

theorem mfold_seamProfile_zero {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) (Ω : ℝ)
    (hsec : ∀ d ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (d, G d) = 0)
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    mfoldPolarStream m G Ω (d, seamProfile G d) = 0 := by
  unfold seamProfile
  by_cases hle : d ≤ Real.pi
  · rw [min_eq_left (by linarith)]
    exact hsec d ⟨hd.1, hle⟩
  · push_neg at hle
    rw [min_eq_right (by linarith)]
    rw [← mfoldPolarStream_reflect hm hG Ω d (G (2 * Real.pi - d))]
    exact hsec (2 * Real.pi - d) ⟨by linarith [hd.2], by linarith⟩

theorem mfold_seamProfile_contDiffAt {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ)
    (hsec : ∀ s ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (s, G s) = 0)
    (hvert : ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      fderiv ℝ (mfoldPolarStream m G Ω) (s, G s) (0, 1) ≠ 0)
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    ContDiffAt ℝ 1 (seamProfile G) d := by
  have hH : ContDiff ℝ 1 (mfoldPolarStream m G Ω) := mfoldPolarStream_contDiff_one hm hG hB Ω
  have hOpen : ∀ᶠ e : ℝ in 𝓝 d, e ∈ Ioo (0 : ℝ) (2 * Real.pi) := IsOpen.mem_nhds isOpen_Ioo hd
  have hZ : ∀ᶠ e : ℝ in 𝓝 d, mfoldPolarStream m G Ω (e, seamProfile G e) = 0 :=
    hOpen.mono fun _ he => mfold_seamProfile_zero hm hG Ω hsec he
  have hv_d : fderiv ℝ (mfoldPolarStream m G Ω) (d, seamProfile G d) (0, 1) ≠ 0 := by
    by_cases hle : d ≤ Real.pi
    · have hsm : seamProfile G d = G d := by unfold seamProfile; rw [min_eq_left (by linarith)]
      rw [hsm]
      exact hvert d ⟨hd.1, hle⟩
    · push_neg at hle
      have hsm : seamProfile G d = G (2 * Real.pi - d) := by
        unfold seamProfile; rw [min_eq_right (by linarith)]
      rw [hsm]
      -- Differentiate y ↦ F(d, y) = F(2π - d, y)
      have hfn : (fun y : ℝ => mfoldPolarStream m G Ω (d, y)) =
          (fun y : ℝ => mfoldPolarStream m G Ω (2 * Real.pi - d, y)) := by
        funext y
        rw [← mfoldPolarStream_reflect hm hG Ω d y]
      have hfd1 : HasDerivAt (fun y : ℝ => mfoldPolarStream m G Ω (d, y))
          (fderiv ℝ (mfoldPolarStream m G Ω) (d, G (2 * Real.pi - d)) (0, 1)) (G (2 * Real.pi - d)) := by
        have h1 := (hH.differentiable (by norm_num) (d, G (2 * Real.pi - d))).hasFDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (d, y)) ((0 : ℝ), (1 : ℝ)) (G (2 * Real.pi - d)) :=
          (hasDerivAt_const _ d).prodMk (hasDerivAt_id _)
        exact h1.comp_hasDerivAt _ h2
      have hfd2 : HasDerivAt (fun y : ℝ => mfoldPolarStream m G Ω (2 * Real.pi - d, y))
          (fderiv ℝ (mfoldPolarStream m G Ω) (2 * Real.pi - d, G (2 * Real.pi - d)) (0, 1))
          (G (2 * Real.pi - d)) := by
        have h1 := (hH.differentiable (by norm_num) (2 * Real.pi - d, G (2 * Real.pi - d))).hasFDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (2 * Real.pi - d, y)) ((0 : ℝ), (1 : ℝ)) (G (2 * Real.pi - d)) :=
          (hasDerivAt_const _ (2 * Real.pi - d)).prodMk (hasDerivAt_id _)
        exact h1.comp_hasDerivAt _ h2
      rw [hfn] at hfd1
      rw [hfd1.unique hfd2]
      exact hvert (2 * Real.pi - d) ⟨by linarith [hd.2], by linarith⟩
  exact scalarZeroGraph_contDiffAt hH.contDiffAt (mfold_seamProfile_continuous hG).continuousAt hZ hv_d

/-! ### 3. Regular `C¹` radial chart on `(0, 2π / m)` and rotation to all `z ^ m ≠ 1` -/

def mfoldSectorParam (m : ℕ) (G : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Real.exp (-(seamProfile G ((m : ℝ) * t)) / (m : ℝ)) : ℂ) * polarUnit t

theorem phaseM_polar_sector {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ))) :
    phaseM m (polarUnit t) = min ((m : ℝ) * t) (2 * Real.pi - (m : ℝ) * t) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmt_lo : 0 < (m : ℝ) * t := mul_pos hmPos ht.1
  have hmt_hi : (m : ℝ) * t < 2 * Real.pi := by
    have := mul_lt_mul_of_pos_left ht.2 hmPos
    rwa [mul_div_cancel₀ _ hmPos.ne'] at this
  by_cases hle : (m : ℝ) * t ≤ Real.pi
  · rw [min_eq_left (by linarith)]
    have h := phaseM_polar (m := m) (θ := t) (by rwa [abs_of_nonneg ht.1.le])
    rwa [abs_of_nonneg ht.1.le] at h
  · push_neg at hle
    rw [min_eq_right (by linarith)]
    let a := polarUnit ((1 : ℤ) * (2 * Real.pi / (m : ℝ)))
    have ha_pow : a ^ m = 1 := polarUnit_int_two_pi_div_pow hm 1
    let t' := 2 * Real.pi / (m : ℝ) - t
    have ht'_pos : 0 < t' := by dsimp [t']; linarith [ht.2]
    have hmt' : (m : ℝ) * t' = 2 * Real.pi - (m : ℝ) * t := by
      dsimp [t']; rw [mul_sub, mul_div_cancel₀ _ hmPos.ne']
    have hmt'_le : (m : ℝ) * |t'| ≤ Real.pi := by
      rw [abs_of_nonneg ht'_pos.le, hmt']; linarith
    have heq : polarUnit t = a * Complex.conjLIE (polarUnit t') := by
      rw [← polarUnit_neg, ← polarUnit_add]
      congr 1
      dsimp [a, t']
      push_cast; ring
    rw [heq, phaseM_mul_root ha_pow, phaseM_conj, phaseM_polar hmt'_le,
      abs_of_nonneg ht'_pos.le, hmt']

theorem mfoldSectorParam_frontier {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ))) :
    mfoldSectorParam m G t ∈ frontier (patchM m G) := by
  rw [patchM_frontier_eq hm hG]
  change ‖mfoldSectorParam m G t‖ = patchRadiusM m G (mfoldSectorParam m G t)
  unfold mfoldSectorParam patchRadiusM
  have hr : 0 < Real.exp (-(seamProfile G ((m : ℝ) * t)) / (m : ℝ)) := Real.exp_pos _
  rw [direction_positive_mul hr, direction_unit (polarUnit_norm _), phaseM_polar_sector hm ht,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, polarUnit_norm, mul_one]
  rfl

theorem mfoldSectorParam_reconstruct {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    {w : ℂ} (hw : w ∈ frontier (patchM m G))
    (ha : Complex.arg w ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ))) :
    mfoldSectorParam m G (Complex.arg w) = w := by
  have hn : ‖w‖ = patchRadiusM m G w := by rwa [patchM_frontier_eq hm hG] at hw
  have hp : 0 < ‖w‖ := hn ▸ Real.exp_pos _
  have hrep : w = (‖w‖ : ℂ) * polarUnit (Complex.arg w) := by
    apply Complex.ext
    · rw [scaledPolar_re]; exact (Complex.norm_mul_cos_arg _).symm
    · rw [scaledPolar_im]; exact (Complex.norm_mul_sin_arg _).symm
  have hd : direction w = polarUnit (Complex.arg w) := by
    conv_lhs => rw [hrep]
    rw [direction_positive_mul hp, direction_unit (polarUnit_norm _)]
  unfold mfoldSectorParam
  have hrad : Real.exp (-(seamProfile G ((m : ℝ) * Complex.arg w)) / (m : ℝ)) = ‖w‖ := by
    rw [hn, patchRadiusM, hd, phaseM_polar_sector hm ha]
    rfl
  rw [hrad, ← hrep]

theorem regularC1FrontierAt_of_sector {m : ℕ} (hm : 2 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ)
    (hsec : ∀ s ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (s, G s) = 0)
    (hvert : ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      fderiv ℝ (mfoldPolarStream m G Ω) (s, G s) (0, 1) ≠ 0)
    {w : ℂ} (hw : w ∈ frontier (patchM m G))
    (ha : Complex.arg w ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ))) :
    RegularC1FrontierAt (patchM m G) w := by
  have hm1 : 1 ≤ m := by omega
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let t := Complex.arg w
  have hmt : (m : ℝ) * t ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    refine ⟨mul_pos hmPos ha.1, ?_⟩
    have := mul_lt_mul_of_pos_left ha.2 hmPos
    rwa [mul_div_cancel₀ _ hmPos.ne'] at this
  have hseam : ContDiffAt ℝ 1 (seamProfile G) ((m : ℝ) * t) :=
    mfold_seamProfile_contDiffAt hm1 hG hB Ω hsec hvert hmt
  let R := fun s : ℝ => Real.exp (-(seamProfile G ((m : ℝ) * s)) / (m : ℝ))
  have hlin : ContDiffAt ℝ 1 (fun s : ℝ => (m : ℝ) * s) t :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun s : ℝ => (m : ℝ) * s)).contDiffAt
  have hR : ContDiffAt ℝ 1 R t :=
    Real.contDiff_exp.contDiffAt.comp t ((hseam.comp t hlin).neg.div_const (m : ℝ))
  have hr : HasDerivAt R (deriv R t) t := (hR.differentiableAt (by norm_num)).hasDerivAt
  have hI := radial_chart_derivative hr (Real.exp_pos _)
  have hcont : ContDiffAt ℝ 1 (mfoldSectorParam m G) t :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t hR).mul polarUnit_contDiff_one.contDiffAt
  have hderiv : deriv (mfoldSectorParam m G) t ≠ 0 := by
    change deriv (fun s => (R s : ℂ) * polarUnit s) t ≠ 0
    rw [hI.1.deriv]
    exact hI.2
  have hOpen : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)) :=
    IsOpen.mem_nhds isOpen_Ioo ha
  -- Since m ≥ 2, 2π/m ≤ π, so w ∉ ℝ_≤0, hence Complex.arg is continuous at w!
  have harg_lt_pi : Complex.arg w < Real.pi := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hmPos]; nlinarith [Real.pi_pos]
    exact ha.2.trans_le hdiv
  have him_pos : 0 < w.im := by
    have hnorm : 0 < ‖w‖ := by
      rw [patchM_frontier_eq hm1 hG] at hw
      exact hw ▸ Real.exp_pos _
    have hsin : 0 < Real.sin (Complex.arg w) := Real.sin_pos_of_pos_of_lt_pi ha.1 harg_lt_pi
    have h := Complex.norm_mul_sin_arg w
    nlinarith
  refine ⟨mfoldSectorParam m G, t, mfoldSectorParam_reconstruct hm1 hG hw ha, hcont, hderiv,
    hOpen.mono fun _ hs => mfoldSectorParam_frontier hm1 hG hs, ?_⟩
  intro U hU
  have hCont : ContinuousAt Complex.arg w := Complex.continuousAt_arg (Or.inr him_pos.ne')
  filter_upwards [hCont.tendsto.eventually hU, hCont.tendsto.eventually hOpen] with u huU huA hu
  exact ⟨Complex.arg u, huU, mfoldSectorParam_reconstruct hm1 hG hu huA⟩

theorem regularC1FrontierAt_of_rotation {D : Set ℂ} {a z : ℂ} (ha : ‖a‖ = 1)
    (hinv : ∀ w, a * w ∈ D ↔ w ∈ D) (hreg : RegularC1FrontierAt D (a * z)) :
    RegularC1FrontierAt D z := by
  let e := unitComplexRotation a ha
  have he_inv : ∀ w, e w ∈ D ↔ w ∈ D := hinv
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hfront : ∀ u, u ∈ frontier D ↔ a * u ∈ frontier D := fun u =>
    (invariant_frontier e he_inv u).symm
  obtain ⟨γ, t, hγt, hγc, hγd, hγf, hγcov⟩ := hreg
  let γ' : ℝ → ℂ := fun s => a⁻¹ * γ s
  refine ⟨γ', t, ?_, contDiffAt_const.mul hγc, ?_, ?_, ?_⟩
  · simp only [γ', hγt, inv_mul_cancel_left₀ ha_ne]
  · have hd : HasDerivAt γ' (a⁻¹ * deriv γ t) t :=
      (hγc.differentiableAt (by norm_num)).hasDerivAt.const_mul a⁻¹
    rw [hd.deriv]
    exact mul_ne_zero (inv_ne_zero ha_ne) hγd
  · filter_upwards [hγf] with s hs
    rw [hfront]
    simpa only [γ', mul_inv_cancel_left₀ ha_ne] using hs
  · intro U hU
    have hmul_cont : ContinuousAt (fun u : ℂ => a * u) z := (continuous_const.mul continuous_id).continuousAt
    filter_upwards [hmul_cont.tendsto.eventually (hγcov U hU)] with u hu huf
    obtain ⟨s, hsU, hγs⟩ := hu ((hfront u).mp huf)
    exact ⟨s, hsU, by simp only [γ', hγs, inv_mul_cancel_left₀ ha_ne]⟩

/-- Main general `m ≥ 2` off-corner `C¹` frontier regularity theorem (pure 3 axioms):
from the 1D fundamental-sector equation `mfoldPolarStream m G Ω (d, G d) = 0` and vertical
nondegeneracy `∂_y (mfoldPolarStream m G Ω) (d, G d) ≠ 0` on `(0, π]`, EVERY non-corner
boundary point `z ∈ frontier (patchM m G)` with `z ^ m ≠ 1` has `RegularC1FrontierAt (patchM m G) z`. -/
theorem mfold_frontier_regular_off_corners {m : ℕ} (hm : 2 ≤ m) {G : ℝ → ℝ} (hG : Continuous G)
    (hG0 : G 0 = 0) (hB : Bornology.IsBounded (patchM m G)) (Ω : ℝ)
    (hsec : ∀ s ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (s, G s) = 0)
    (hvert : ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      fderiv ℝ (mfoldPolarStream m G Ω) (s, G s) (0, 1) ≠ 0) :
    ∀ z ∈ frontier (patchM m G), z ^ m ≠ 1 → RegularC1FrontierAt (patchM m G) z := by
  have hm1 : 1 ≤ m := by omega
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hstepPos : (0 : ℝ) < 2 * Real.pi / (m : ℝ) := by positivity
  intro z hz hne
  have hn : ‖z‖ = patchRadiusM m G z := by rwa [patchM_frontier_eq hm1 hG] at hz
  have hz_pos : 0 < ‖z‖ := hn ▸ Real.exp_pos _
  have hz_rep : z = (‖z‖ : ℂ) * polarUnit (Complex.arg z) := by
    apply Complex.ext
    · rw [scaledPolar_re]; exact (Complex.norm_mul_cos_arg z).symm
    · rw [scaledPolar_im]; exact (Complex.norm_mul_sin_arg z).symm
  let step := 2 * Real.pi / (m : ℝ)
  let k : ℤ := ⌊Complex.arg z / step⌋
  let θ' : ℝ := Complex.arg z - (k : ℝ) * step
  have hθ'_lo : 0 ≤ θ' := by
    have hfl : (k : ℝ) ≤ Complex.arg z / step := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hfl hstepPos.le
    rw [div_mul_cancel₀ _ hstepPos.ne'] at hmul
    dsimp [θ']; linarith
  have hθ'_hi : θ' < step := by
    have hfl : Complex.arg z / step < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl hstepPos
    rw [div_mul_cancel₀ _ hstepPos.ne'] at hmul
    dsimp [θ']; linarith
  let a := polarUnit ((-k : ℤ) * step)
  have ha_pow : a ^ m = 1 := polarUnit_int_two_pi_div_pow hm1 (-k)
  have ha_norm : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one hm1 ha_pow
  let eRot := unitComplexRotation a ha_norm
  have hRot : ∀ u, eRot u ∈ patchM m G ↔ u ∈ patchM m G := fun u => by
    change a * u ∈ patchM m G ↔ u ∈ patchM m G
    exact patchM_root_rot hm1 G ha_pow u
  have haz_front : a * z ∈ frontier (patchM m G) := (invariant_frontier eRot hRot z).2 hz
  have haz_rep : a * z = (‖z‖ : ℂ) * polarUnit θ' := by
    conv_lhs => rw [hz_rep]
    have hmul_c : a * ((‖z‖ : ℂ) * polarUnit (Complex.arg z)) =
        (‖z‖ : ℂ) * (a * polarUnit (Complex.arg z)) := by ring
    rw [hmul_c, ← polarUnit_add]
    congr 2; push_cast [θ']; ring
  have hθ'_le_pi : θ' ≤ Real.pi := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : step ≤ Real.pi := by dsimp [step]; rw [div_le_iff₀ hmPos]; nlinarith [Real.pi_pos]
    linarith
  have harg_az : Complex.arg (a * z) = θ' := by
    rw [haz_rep, Complex.arg_real_mul _ hz_pos]
    have he : polarUnit θ' = (Real.cos θ' : ℂ) + (Real.sin θ' : ℂ) * Complex.I := by
      apply Complex.ext <;> simp only [polarUnit, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [he]
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
      (Complex.arg_cos_add_sin_mul_I (θ := θ') ⟨by linarith [Real.pi_pos], hθ'_le_pi⟩)
  have hθ'_pos : 0 < θ' := by
    rcases eq_or_lt_of_le hθ'_lo with h0 | hpos
    · exfalso
      have hp0 : polarUnit θ' = 1 := by
        rw [← h0]; apply Complex.ext <;> simp [polarUnit]
      have hdir : direction (a * z) = 1 := by
        rw [haz_rep, hp0, direction_positive_mul hz_pos,
          direction_unit (by simp : ‖(1 : ℂ)‖ = 1)]
      have hnorm_az : ‖a * z‖ = 1 := by
        have h1 : ‖a * z‖ = patchRadiusM m G (a * z) := by rwa [patchM_frontier_eq hm1 hG] at haz_front
        rw [h1, patchRadiusM, hdir, (phaseM_zero_iff (by simp : ‖(1 : ℂ)‖ = 1)).mpr (one_pow m), hG0]
        simp
      have hz_norm1 : ‖z‖ = 1 := by
        rw [norm_mul, ha_norm, one_mul] at hnorm_az; exact hnorm_az
      have haz1 : a * z = 1 := by rw [haz_rep, hz_norm1, hp0]; simp
      have hpow : z ^ m = 1 := by
        have h1 : (a * z) ^ m = 1 := by rw [haz1, one_pow]
        rwa [mul_pow, ha_pow, one_mul] at h1
      exact hne hpow
    · exact hpos
  exact regularC1FrontierAt_of_rotation ha_norm (patchM_root_rot hm1 G ha_pow)
    (regularC1FrontierAt_of_sector hm hG hB Ω hsec hvert haz_front (by rw [harg_az]; exact ⟨hθ'_pos, hθ'_hi⟩))

end
#print axioms mfoldStream_contDiff_one
#print axioms mfoldPolarStream_contDiff_one
#print axioms mfold_seamProfile_contDiffAt
#print axioms mfold_frontier_regular_off_corners
end VortexM2
