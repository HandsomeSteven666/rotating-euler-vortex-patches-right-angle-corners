import VortexM2.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter Topology
namespace VortexM2
noncomputable section

def polarUnit (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

theorem polarUnit_norm (θ : ℝ) : ‖polarUnit θ‖ = 1 := by
  have h : Complex.normSq (polarUnit θ) = 1 := by
    unfold polarUnit
    rw [Complex.normSq_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (polarUnit θ)]

def cornerRadius (G : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-(G (2 * t)) / 2)

def cornerArc (G : ℝ → ℝ) (side : ℝ) (t : ℝ) : ℂ :=
  (cornerRadius G t : ℂ) * polarUnit (side * t)

theorem cornerArc_on_boundary {G : ℝ → ℝ} (hG : Continuous G)
    {side t : ℝ} (hs : |side| = 1) (ht : 0 ≤ t) (hπ : t ≤ Real.pi / 2) :
    cornerArc G side t ∈ frontier (patch G) := by
  have habs : |side * t| = t := by rw [abs_mul, hs, abs_of_nonneg ht, one_mul]
  have hp : |side * t| ≤ Real.pi / 2 := by rw [habs]; exact hπ
  have hphase : phase (polarUnit (side * t)) = 2 * t := by
    simpa only [polarUnit, habs] using phase_polar hp
  have hr : 0 < cornerRadius G t := Real.exp_pos _
  rw [patch_frontier_eq hG]
  change ‖cornerArc G side t‖ = patchRadius G (cornerArc G side t)
  rw [cornerArc, patchRadius, direction_positive_mul hr, direction_unit (polarUnit_norm _),
    hphase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    polarUnit_norm, mul_one]
  rfl

theorem cornerRadius_deriv {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) :
    HasDerivWithinAt (cornerRadius G) (-1) (Ici 0) 0 := by
  have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hm : MapsTo (fun t : ℝ => 2 * t) (Ici 0) (Ici 0) :=
    fun t ht => show 0 ≤ (2 : ℝ) * t from mul_nonneg (by norm_num) (show 0 ≤ t from ht)
  have hg : HasDerivWithinAt (fun t => G (2 * t)) 2 (Ici 0) 0 := by
    have hd' : HasDerivWithinAt G 1 (Ici 0) (2 * (0 : ℝ)) := by simpa using hd
    simpa [Function.comp_def] using hd'.comp 0 hl.hasDerivWithinAt hm
  have hh := (hg.neg.div_const 2).exp
  norm_num [h0] at hh
  exact hh

theorem cornerArc_deriv_re {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) (side : ℝ) :
    HasDerivWithinAt (fun t => (cornerArc G side t).re) (-1) (Ici 0) 0 := by
  have hside : HasDerivAt (fun t : ℝ => side * t) side 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul side
  have hc : HasDerivAt (fun t => Real.cos (side * t)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (side * 0)).comp 0 hside
  have hh := (cornerRadius_deriv h0 hd).mul hc.hasDerivWithinAt
  have hr : ∀ t, (cornerArc G side t).re = cornerRadius G t * Real.cos (side * t) := by
    intro t
    simp only [cornerArc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, polarUnit]
  simp only [hr]
  simpa [cornerRadius, h0] using hh

theorem cornerArc_deriv_im {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) (side : ℝ) :
    HasDerivWithinAt (fun t => (cornerArc G side t).im) side (Ici 0) 0 := by
  have hside : HasDerivAt (fun t : ℝ => side * t) side 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul side
  have hc : HasDerivAt (fun t => Real.sin (side * t)) side 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (side * 0)).comp 0 hside
  have hh := (cornerRadius_deriv h0 hd).mul hc.hasDerivWithinAt
  have hi : ∀ t, (cornerArc G side t).im = cornerRadius G t * Real.sin (side * t) := by
    intro t
    simp only [cornerArc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, polarUnit]
  simp only [hi]
  simpa [cornerRadius, h0] using hh

theorem scaledPolar_mem_patch_iff {G : ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hθ : |θ| ≤ Real.pi / 2) :
    (r : ℂ) * polarUnit θ ∈ patch G ↔ r < cornerRadius G |θ| := by
  change ‖(r : ℂ) * polarUnit θ‖ < patchRadius G ((r : ℂ) * polarUnit θ) ↔ _
  have hφ : phase (polarUnit θ) = 2 * |θ| := phase_polar hθ
  rw [patchRadius, direction_positive_mul hr, direction_unit (polarUnit_norm _),
    hφ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, polarUnit_norm, mul_one]
  rfl

def polarRay (a b t : ℝ) : ℂ := ((1 + a * t : ℝ) : ℂ) * polarUnit (b * t)

theorem radialGap_deriv {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) (a b : ℝ) :
    HasDerivWithinAt (fun t : ℝ => cornerRadius G (|b| * t) - (1 + a * t))
      (-|b| - a) (Ici 0) 0 := by
  have hl : HasDerivAt (fun t : ℝ => |b| * t) |b| 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul |b|
  have hm : MapsTo (fun t : ℝ => |b| * t) (Ici 0) (Ici 0) :=
    fun t ht => show 0 ≤ |b| * t from mul_nonneg (abs_nonneg _) (show 0 ≤ t from ht)
  have hr' : HasDerivWithinAt (cornerRadius G) (-1) (Ici 0) (|b| * 0) := by
    simpa using cornerRadius_deriv h0 hd
  have hr := hr'.comp 0 hl.hasDerivWithinAt hm
  have ha : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1
  simpa [Function.comp_def] using hr.sub ha.hasDerivWithinAt

theorem eventually_polarRay_comparison (G : ℝ → ℝ) (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      polarRay a b t ∈ patch G ↔ 0 < cornerRadius G (|b| * t) - (1 + a * t) := by
  have ha0 : ContinuousAt (fun t : ℝ => 1 + a * t) 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  have hb0 : ContinuousAt (fun t : ℝ => |b * t|) 0 :=
    (continuous_const.mul continuous_id).abs.continuousAt
  have hA : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + a * t :=
    continuousAt_const.eventually_lt ha0 (by norm_num)
  have hB : ∀ᶠ t : ℝ in 𝓝 0, |b * t| < Real.pi / 2 :=
    hb0.eventually_lt continuousAt_const (by simpa using half_pos Real.pi_pos)
  filter_upwards [hA.filter_mono nhdsWithin_le_nhds,
    hB.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ha hb ht
  have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
  unfold polarRay
  rw [scaledPolar_mem_patch_iff ha hb.le, abs_mul, abs_of_nonneg ht', sub_pos]

theorem corner_ray_interior {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) {a b : ℝ} (hab : a + |b| < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, polarRay a b t ∈ patch G := by
  let f : ℝ → ℝ := fun t => cornerRadius G (|b| * t) - (1 + a * t)
  have hf0 : f 0 = 0 := by simp [f, cornerRadius, h0]
  have hf : HasDerivWithinAt f (-|b| - a) (Ioi 0) 0 :=
    (radialGap_deriv h0 hd a b).mono Ioi_subset_Ici_self
  have hz := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hf
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < slope f 0 t :=
    tendsto_const_nhds.eventually_lt hz (by linarith)
  filter_upwards [eventually_polarRay_comparison G a b, hp, self_mem_nhdsWithin] with t ht hs htp
  rw [slope_def_field, hf0, sub_zero, sub_zero] at hs
  exact ht.mpr ((div_pos_iff_of_pos_right (show 0 < t from htp)).mp hs)

theorem corner_ray_exterior {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) {a b : ℝ} (hab : 0 < a + |b|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, polarRay a b t ∉ patch G := by
  let f : ℝ → ℝ := fun t => cornerRadius G (|b| * t) - (1 + a * t)
  have hf0 : f 0 = 0 := by simp [f, cornerRadius, h0]
  have hf : HasDerivWithinAt f (-|b| - a) (Ioi 0) 0 :=
    (radialGap_deriv h0 hd a b).mono Ioi_subset_Ici_self
  have hz := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hf
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, slope f 0 t < 0 := hz.eventually_lt_const (by linarith)
  filter_upwards [eventually_polarRay_comparison G a b, hp, self_mem_nhdsWithin] with t ht hs htp
  rw [slope_def_field, hf0, sub_zero, sub_zero] at hs
  exact fun hm => (not_lt_of_ge (div_nonneg (ht.mp hm).le (show 0 ≤ t from (show 0 < t from htp).le))) hs

/-- The strict interior side is the positive span of the two outgoing
tangents, rather than the complementary reflex sector. -/
theorem inward_sector_iff (a b : ℝ) :
    a + |b| < 0 ↔ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ a = -c - d ∧ b = c - d := by
  constructor
  · intro hab
    have hba : a + b < 0 := lt_of_le_of_lt (add_le_add_left (le_abs_self b) a) hab
    have hbb : a - b < 0 := by
      have h := lt_of_le_of_lt (add_le_add_left (neg_le_abs b) a) hab
      linarith
    exact ⟨(-a+b)/2, (-a-b)/2, by linarith, by linarith, by ring, by ring⟩
  · rintro ⟨c,d,hc,hd,rfl,rfl⟩
    rcases le_total 0 (c-d) with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith

theorem outgoing_tangents_dot_zero : (-1 : ℝ) * (-1) + 1 * (-1) = 0 := by norm_num

theorem opposite_corner_ray_interior {G : ℝ → ℝ} (h0 : G 0 = 0)
    (hd : HasDerivWithinAt G 1 (Ici 0) 0) {a b : ℝ} (hab : a + |b| < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, -polarRay a b t ∈ patch G :=
  (corner_ray_interior h0 hd hab).mono (fun t ht => (patch_central G (polarRay a b t)).mp ht)

end
end VortexM2
#print axioms VortexM2.cornerArc_on_boundary
#print axioms VortexM2.cornerArc_deriv_re
#print axioms VortexM2.cornerArc_deriv_im

#print axioms VortexM2.corner_ray_interior
#print axioms VortexM2.corner_ray_exterior

#print axioms VortexM2.inward_sector_iff
#print axioms VortexM2.opposite_corner_ray_interior
