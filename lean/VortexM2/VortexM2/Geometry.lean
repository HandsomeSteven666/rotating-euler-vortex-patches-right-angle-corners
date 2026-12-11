import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
open Set Filter Topology
namespace VortexM2
noncomputable section

def phase (z : ℂ) : ℝ := 2 * Real.arccos |z.re|
theorem phase_nonneg (z : ℂ) : 0 ≤ phase z :=
  mul_nonneg (by norm_num) (Real.arccos_nonneg _)
theorem phase_le_pi (z : ℂ) : phase z ≤ Real.pi := by
  have h : Real.arccos |z.re| ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  unfold phase
  linarith
@[simp] theorem phase_neg (z : ℂ) : phase (-z) = phase z := by simp [phase]
theorem phase_continuous : Continuous phase :=
  continuous_const.mul (Real.continuous_arccos.comp Complex.continuous_re.abs)
theorem phase_polar {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    phase ⟨Real.cos θ, Real.sin θ⟩ = 2 * |θ| := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hθ).1, (abs_le.mp hθ).2⟩
  have hπ : |θ| ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos : Real.cos θ = Real.cos |θ| := by
    rcases le_total 0 θ with hp | hn
    · simp [abs_of_nonneg hp]
    · simp [abs_of_nonpos hn, Real.cos_neg]
  change 2 * Real.arccos |Real.cos θ| = 2 * |θ|
  rw [abs_of_nonneg hc, hcos, Real.arccos_cos (abs_nonneg θ) hπ]
theorem phase_zero_iff {z : ℂ} (hz : ‖z‖ = 1) : phase z = 0 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have hr : 1 ≤ |z.re| := Real.arccos_eq_zero.mp (by unfold phase at h; linarith)
    have hs := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow] at hs
    have hs' : z.re * z.re + z.im * z.im = 1 := by simpa [Complex.normSq_apply] using hs
    have hi : z.im = 0 := by
      rcases le_total 0 z.re with hp | hn
      · rw [abs_of_nonneg hp] at hr
        nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
      · rw [abs_of_nonpos hn] at hr
        nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
    have hs'' : (z.re - 1) * (z.re + 1) = 0 := by
      rw [hi] at hs'
      nlinarith
    rcases mul_eq_zero.mp hs'' with hp | hn
    · left
      apply Complex.ext
      · simpa using sub_eq_zero.mp hp
      · simpa using hi
    · right
      apply Complex.ext
      · simp
        linarith
      · simpa using hi
  · rintro (rfl | rfl) <;> simp [phase]

def direction (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
def patchRadius (G : ℝ → ℝ) (z : ℂ) : ℝ := Real.exp (-(G (phase (direction z))) / 2)
def patch (G : ℝ → ℝ) : Set ℂ := {z | ‖z‖ < patchRadius G z}
@[simp] theorem direction_neg (z : ℂ) : direction (-z) = -direction z := by simp [direction, neg_div]
theorem direction_unit {z : ℂ} (hz : ‖z‖ = 1) : direction z = z := by simp [direction, hz]
theorem patch_central (G : ℝ → ℝ) : ∀ z, z ∈ patch G ↔ -z ∈ patch G := by
  intro z
  simp [patch, patchRadius]
theorem patchRadius_contAt {G : ℝ → ℝ} (hG : Continuous G) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (patchRadius G) z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have hd : ContinuousAt direction z := continuousAt_id.div
    ((Complex.continuous_ofReal.comp continuous_norm).continuousAt) hn
  have hs : Continuous fun x : ℝ => Real.exp (-(G x) / 2) :=
    Real.continuous_exp.comp (hG.neg.div_const 2)
  exact hs.continuousAt.comp (phase_continuous.continuousAt.comp hd)
theorem closure_patch_radius {G : ℝ → ℝ} (hG : Continuous G) {z : ℂ}
    (hz : z ≠ 0) (hcl : z ∈ closure (patch G)) : ‖z‖ ≤ patchRadius G z := by
  by_contra! h
  have hev := (patchRadius_contAt hG hz).eventually_lt continuous_norm.continuousAt h
  exact (mem_closure_iff_frequently.mp hcl)
    (hev.mono fun w hw hw' => (not_lt_of_ge (le_of_lt hw)) (show ‖w‖ < patchRadius G w from hw'))
theorem origin_mem_patch (G : ℝ → ℝ) : (0 : ℂ) ∈ patch G := by
  change ‖(0 : ℂ)‖ < Real.exp _
  simpa using Real.exp_pos (-(G (phase (direction 0))) / 2)
theorem patch_isOpen {G : ℝ → ℝ} (hG : Continuous G) : IsOpen (patch G) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z = 0
  · subst z
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).bddAbove_image hG.continuousOn
    apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 (Real.exp_pos (-M / 2)))
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hGw : G (phase (direction w)) ≤ M :=
      hM (mem_image_of_mem G ⟨phase_nonneg _, phase_le_pi _⟩)
    exact lt_of_lt_of_le hw (Real.exp_le_exp.mpr (by linarith))
  · exact continuous_norm.continuousAt.eventually_lt (patchRadius_contAt hG h) hz
theorem direction_positive_mul {t : ℝ} (ht : 0 < t) (z : ℂ) :
    direction ((t : ℂ) * z) = direction z := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  rw [direction, direction, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      Complex.ofReal_mul, mul_div_mul_left _ _ htc]
theorem patch_radial_segment {G : ℝ → ℝ} {z : ℂ} (hz : z ∈ patch G)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t : ℂ) * z ∈ patch G := by
  rcases eq_or_lt_of_le h0 with ht | ht
  · simpa [← ht] using origin_mem_patch G
  · change ‖(t : ℂ) * z‖ < patchRadius G ((t : ℂ) * z)
    rw [patchRadius, direction_positive_mul ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) h1)
      (show ‖z‖ < patchRadius G z from hz)
theorem patch_starConvex (G : ℝ → ℝ) : StarConvex ℝ (0 : ℂ) (patch G) := by
  intro z hz a b ha hb hab
  simpa [Complex.real_smul] using
    (patch_radial_segment hz hb (show b ≤ 1 by linarith))
theorem patch_contractible (G : ℝ → ℝ) : ContractibleSpace (patch G) :=
  (patch_starConvex G).contractibleSpace ⟨0, origin_mem_patch G⟩
theorem patch_closure_eq {G : ℝ → ℝ} (hG : Continuous G) :
    closure (patch G) = {z | ‖z‖ ≤ patchRadius G z} := by
  ext z
  constructor
  · intro hcl
    by_cases hz : z = 0
    · subst z
      exact le_of_lt (show ‖(0 : ℂ)‖ < patchRadius G 0 from origin_mem_patch G)
    · exact closure_patch_radius hG hz hcl
  · intro hz
    by_cases h0 : z = 0
    · subst z
      exact subset_closure (origin_mem_patch G)
    · let f : ℝ → ℂ := fun t => (t : ℂ) * z
      have hf : Continuous f := Complex.continuous_ofReal.mul continuous_const
      have hI : (1 : ℝ) ∈ closure (Ioo 0 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_rfl⟩
      have hImg : f '' Ioo 0 1 ⊆ patch G := by
        rintro _ ⟨t, ht, rfl⟩
        change ‖(t : ℂ) * z‖ < patchRadius G ((t : ℂ) * z)
        rw [patchRadius, direction_positive_mul ht.1, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht.1]
        exact lt_of_lt_of_le (mul_lt_of_lt_one_left (norm_pos_iff.mpr h0) ht.2) hz
      have hF := closure_mono hImg (image_closure_subset_closure_image hf (mem_image_of_mem f hI))
      simpa [f] using hF
theorem patch_frontier_eq {G : ℝ → ℝ} (hG : Continuous G) :
    frontier (patch G) = {z | ‖z‖ = patchRadius G z} := by
  rw [frontier, (patch_isOpen hG).interior_eq, patch_closure_eq hG]
  ext z
  change (‖z‖ ≤ patchRadius G z ∧ ¬ ‖z‖ < patchRadius G z) ↔ _
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, not_lt_of_ge h.ge⟩⟩
def HasRotation (D : Set ℂ) (a : ℂ) : Prop := ‖a‖ = 1 ∧ ∀ z : ℂ, z ∈ D ↔ a * z ∈ D
theorem patch_exact_twofold {G : ℝ → ℝ} (hG : Continuous G) (h0 : G 0 = 0)
    (hpos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) :
    ∀ a, HasRotation (patch G) a ↔ a = 1 ∨ a = -1 := by
  intro a
  constructor
  · intro ha
    have hOne : (1 : ℂ) ∈ closure (patch G) := by
      rw [patch_closure_eq hG]
      have hp : phase (1 : ℂ) = 0 := by simp [phase]
      change ‖(1 : ℂ)‖ ≤ patchRadius G 1
      simp [patchRadius, direction_unit (by simp : ‖(1 : ℂ)‖ = 1), hp, h0]
    have hs : (fun w : ℂ => a * w) '' patch G ⊆ patch G := by
      rintro _ ⟨w, hw, rfl⟩
      exact (ha.2 w).mp hw
    have hc : Continuous (fun w : ℂ => a * w) := continuous_const.mul continuous_id
    have hcl : a ∈ closure (patch G) := by
      simpa only [mul_one] using
        closure_mono hs (image_closure_subset_closure_image hc (mem_image_of_mem _ hOne))
    rw [patch_closure_eq hG] at hcl
    change ‖a‖ ≤ patchRadius G a at hcl
    rw [ha.1, patchRadius, direction_unit ha.1, ← Real.exp_zero] at hcl
    have hg := Real.exp_le_exp.mp hcl
    apply (phase_zero_iff ha.1).mp
    by_contra h
    have hq := hpos _ (lt_of_le_of_ne (phase_nonneg a) (Ne.symm h)) (phase_le_pi a)
    linarith
  · rintro (rfl | rfl)
    · simp [HasRotation]
    · refine ⟨by simp, ?_⟩
      simpa only [neg_one_mul] using patch_central G
theorem patch_subset_unit_ball {G : ℝ → ℝ}
    (h0 : G 0 = 0) (hpos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) :
    patch G ⊆ Metric.ball 0 1 := by
  intro z hz
  have hp := phase_nonneg (direction z)
  have hg : 0 ≤ G (phase (direction z)) := by
    rcases eq_or_lt_of_le hp with hh | hh
    · rw [← hh, h0]
    · exact (hpos _ hh (phase_le_pi _)).le
  have hR : patchRadius G z ≤ 1 := by
    simpa [patchRadius] using Real.exp_le_exp.mpr
      (show -(G (phase (direction z))) / 2 ≤ 0 by linarith)
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le (show ‖z‖ < patchRadius G z from hz) hR

def boundaryPoint (G : ℝ → ℝ) (w : ℂ) : ℂ := (patchRadius G w : ℂ) * w

theorem patchRadius_pos (G : ℝ → ℝ) (z : ℂ) : 0 < patchRadius G z := Real.exp_pos _

theorem direction_norm_one {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem direction_boundaryPoint {G : ℝ → ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    direction (boundaryPoint G w) = w := by
  rw [boundaryPoint, direction_positive_mul (patchRadius_pos G w), direction_unit hw]

theorem boundaryPoint_frontier {G : ℝ → ℝ} (hG : Continuous G) {w : ℂ} (hw : ‖w‖ = 1) :
    boundaryPoint G w ∈ frontier (patch G) := by
  rw [patch_frontier_eq hG]
  change ‖boundaryPoint G w‖ = patchRadius G (boundaryPoint G w)
  rw [patchRadius, direction_boundaryPoint hw, boundaryPoint, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (patchRadius_pos G w), hw, mul_one,
      patchRadius, direction_unit hw]

theorem frontier_eq_radial_image {G : ℝ → ℝ} (hG : Continuous G) :
    frontier (patch G) = boundaryPoint G '' {w | ‖w‖ = 1} := by
  ext z
  constructor
  · intro hz
    have hz' := hz
    rw [patch_frontier_eq hG] at hz'
    change ‖z‖ = patchRadius G z at hz'
    have hn : ‖z‖ ≠ 0 := by rw [hz']; exact ne_of_gt (patchRadius_pos G z)
    have hnC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have hw := direction_norm_one (norm_ne_zero_iff.mp hn)
    refine ⟨direction z, hw, ?_⟩
    change (patchRadius G (direction z) : ℂ) * direction z = z
    have hR : patchRadius G (direction z) = patchRadius G z := by
      simp only [patchRadius, direction_unit hw]
    rw [hR, ← hz', direction, mul_div_cancel₀ _ hnC]
  · rintro ⟨w, hw, rfl⟩
    exact boundaryPoint_frontier hG hw

end
end VortexM2
#print axioms VortexM2.patch_exact_twofold
#print axioms VortexM2.patch_frontier_eq
#print axioms VortexM2.patch_contractible

#print axioms VortexM2.patch_subset_unit_ball
#print axioms VortexM2.frontier_eq_radial_image
