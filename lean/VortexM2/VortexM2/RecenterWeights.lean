import VortexM2.CandidateBounds

namespace VortexM2
noncomputable section

def radialWeight (z : ℝ) : ℝ := (1 + Real.sqrt (1-Real.exp (1-z⁻¹)))/2

theorem radialWeight_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    radialWeight y ≤ radialWeight x := by
  have hi : y⁻¹ ≤ x⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hx hxy
  have he := Real.exp_le_exp.mpr (sub_le_sub_left hi 1)
  unfold radialWeight
  have hs := Real.sqrt_le_sqrt (sub_le_sub_left he 1)
  linarith

theorem exp_lower_grid {u : ℝ} (hu : u ≤ 128) :
    (1-u/128)^128 ≤ Real.exp (-u) := by
  have hbase : 0 ≤ 1-u/128 := by linarith
  have hstep : 1-u/128 ≤ Real.exp (-u/128) := by
    have hl := Real.add_one_le_exp (-u/128)
    linarith
  calc
    (1-u/128)^128 ≤ Real.exp (-u/128)^128 := pow_le_pow_left₀ hbase hstep _
    _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem radialWeight_bound {a w z : ℝ} (ha : 0 < a) (hz : a ≤ z)
    (hu : a⁻¹-1 ≤ 128) (hw : 0 ≤ 2*w-1)
    (h : 1-(1-(a⁻¹-1)/128)^128 ≤ (2*w-1)^2) : radialWeight z ≤ w := by
  apply (radialWeight_antitone ha hz).trans
  have he := exp_lower_grid hu
  have hs : Real.sqrt (1-Real.exp (1-a⁻¹)) ≤ 2*w-1 := by
    apply (Real.sqrt_le_left hw).mpr
    rw [show 1-a⁻¹ = -(a⁻¹-1) by ring]
    linarith
  unfold radialWeight
  linarith

theorem seven_leaf_radial_majorants :
    (∀ z, (1/4 : ℝ) ≤ z → radialWeight z ≤ 989/1000) ∧
    (∀ z, (3/8 : ℝ) ≤ z → radialWeight z ≤ 952/1000) ∧
    (∀ z, (1/2 : ℝ) ≤ z → radialWeight z ≤ 899/1000) ∧
    (∀ z, (3/4 : ℝ) ≤ z → radialWeight z ≤ 768/1000) ∧
    (∀ z, (7/8 : ℝ) ≤ z → radialWeight z ≤ 684/1000) ∧
    (∀ z, (15/16 : ℝ) ≤ z → radialWeight z ≤ 629/1000) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro z hz <;>
    exact radialWeight_bound (by norm_num) hz (by norm_num) (by norm_num) (by norm_num)

theorem radialWeight_le_one (z : ℝ) : radialWeight z ≤ 1 := by
  have h : Real.sqrt (1-Real.exp (1-z⁻¹)) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [Real.exp_pos (1-z⁻¹)])
  unfold radialWeight
  linarith

def centerDiffPoly (z : ℝ) : ℝ :=
  z * (centerPolynomial oldCoefficients z - centerPolynomial newCoefficients z)

theorem center_weighted_difference {d : ℝ} (hd : 0 < d) (hπ : d ≤ Real.pi) :
    |(newCenter d - oldCenter d)/d| =
      radialWeight (centerZ d) * |centerDiffPoly (centerZ d)| := by
  have he : (newCenter d - oldCenter d)/d =
      (1-d/(2*Real.pi)) * centerDiffPoly (centerZ d) := by
    unfold newCenter oldCenter candidateProfile centerA centerDiffPoly
    field_simp [hd.ne', Real.pi_pos.ne']
    ring
  have hw : 1 - d/(2*Real.pi) = radialWeight (centerZ d) :=
    displacement_radial_weight hd hπ
  rw [he, hw, abs_mul, abs_of_nonneg]
  unfold radialWeight
  positivity

theorem recentering_bound_of_polynomial_leaves
    (h : ∀ z : ℝ, 0 < z → z ≤ 1 →
      radialWeight z * |centerDiffPoly z| ≤ (1/625000000 : ℝ)) :
    ∀ d : PhaseInterval, 0 < (d : ℝ) →
      |(newCenter d - oldCenter d)/(d : ℝ)| ≤ (1/625000000 : ℝ) := by
  intro d hd
  rw [center_weighted_difference hd d.2.2]
  exact h _ (centerZ_range hd d.2.2).1 (centerZ_range hd d.2.2).2

/-- Rational coefficient-only obligations for the seven archived leaves. -/
def SevenLeafPolynomialBounds : Prop :=
    (∀ z : ℝ, 0 ≤ z → z ≤ 1/4 → |centerDiffPoly z| ≤ 6771/10000000000000) ∧
    (∀ z : ℝ, 1/4 ≤ z → z ≤ 3/8 → |centerDiffPoly z| ≤ 12980/10000000000000) ∧
    (∀ z : ℝ, 3/8 ≤ z → z ≤ 1/2 → |centerDiffPoly z| ≤ 16716/10000000000000) ∧
    (∀ z : ℝ, 1/2 ≤ z → z ≤ 3/4 → |centerDiffPoly z| ≤ 17445/10000000000000) ∧
    (∀ z : ℝ, 3/4 ≤ z → z ≤ 7/8 → |centerDiffPoly z| ≤ 16833/10000000000000) ∧
    (∀ z : ℝ, 7/8 ≤ z → z ≤ 15/16 → |centerDiffPoly z| ≤ 16796/10000000000000) ∧
    (∀ z : ℝ, 15/16 ≤ z → z ≤ 1 → |centerDiffPoly z| ≤ 24312/10000000000000)

theorem seven_leaf_assembly (h : SevenLeafPolynomialBounds) :
    ∀ d : PhaseInterval, 0 < (d : ℝ) →
      |(newCenter d - oldCenter d)/(d : ℝ)| ≤ (1/625000000 : ℝ) := by
  apply recentering_bound_of_polynomial_leaves
  intro z hz hz1
  rcases h with ⟨p0,p1,p2,p3,p4,p5,p6⟩
  rcases seven_leaf_radial_majorants with ⟨w1,w2,w3,w4,w5,w6⟩
  have aux {b c : ℝ} (hw : radialWeight z ≤ b) (hp : |centerDiffPoly z| ≤ c) (hb : 0 ≤ b)
      (hbc : b*c ≤ 1/625000000) : radialWeight z * |centerDiffPoly z| ≤ 1/625000000 :=
    (mul_le_mul hw hp (abs_nonneg _) hb).trans hbc
  by_cases h0 : z ≤ 1/4
  · exact aux (radialWeight_le_one z) (p0 z hz.le h0) (by norm_num) (by norm_num)
  by_cases h1 : z ≤ 3/8
  · exact aux (w1 z (le_of_not_ge h0)) (p1 z (le_of_not_ge h0) h1) (by norm_num) (by norm_num)
  by_cases h2 : z ≤ 1/2
  · exact aux (w2 z (le_of_not_ge h1)) (p2 z (le_of_not_ge h1) h2) (by norm_num) (by norm_num)
  by_cases h3 : z ≤ 3/4
  · exact aux (w3 z (le_of_not_ge h2)) (p3 z (le_of_not_ge h2) h3) (by norm_num) (by norm_num)
  by_cases h4 : z ≤ 7/8
  · exact aux (w4 z (le_of_not_ge h3)) (p4 z (le_of_not_ge h3) h4) (by norm_num) (by norm_num)
  by_cases h5 : z ≤ 15/16
  · exact aux (w5 z (le_of_not_ge h4)) (p5 z (le_of_not_ge h4) h5) (by norm_num) (by norm_num)
  · exact aux (w6 z (le_of_not_ge h5)) (p6 z (le_of_not_ge h5) hz1) (by norm_num) (by norm_num)

end
end VortexM2
#print axioms VortexM2.seven_leaf_radial_majorants

#print axioms VortexM2.center_weighted_difference
#print axioms VortexM2.recentering_bound_of_polynomial_leaves

#print axioms VortexM2.seven_leaf_assembly
