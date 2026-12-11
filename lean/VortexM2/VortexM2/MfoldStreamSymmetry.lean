import VortexM2.MfoldWeakEuler

/-!
# General `m`-Fold Stream Symmetry & Sector Reduction (`m ≥ 1`, Pure 3 Axioms)

Eliminates `hStreamConst` (constancy of the rotating stream function on the full boundary
`frontier (patchM m G)`) by reducing it strictly to the 1D fundamental-sector boundary equation
`∀ d ∈ (0, π], mfoldPolarStream m G Ω (d, G d) = 0`:

1. `patchM_conj`: conjugation invariance of `patchM m G`.
2. `mfoldStream_invariant`: isometry invariance of `mfoldStream m G Ω`.
3. `mfoldPolarStream_reflect`: reflection symmetry `F (2π - d, y) = F (d, y)`.
4. `mfoldStream_constant_frontier_of_sector_eq`: 1D fundamental-sector equation on `(0, π]`
   implies constancy of `mfoldStream m G Ω` on the ENTIRE frontier `frontier (patchM m G)`.
5. `patchM_weakEuler_of_sector_eq`: 1D fundamental-sector equation on `(0, π]` alone implies
   the full distributional 2D incompressible weak Euler equation `IsRotatingEulerWeak (patchM m G) Ω`.
-/

open Set MeasureTheory
namespace VortexM2
noncomputable section

def mfoldPolarPoint (m : ℕ) (d y : ℝ) : ℂ :=
  (Real.exp (-(y / (m : ℝ))) : ℂ) * polarUnit (d / (m : ℝ))

def mfoldPolarStream (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) (p : ℝ × ℝ) : ℝ :=
  mfoldStream m G Ω (mfoldPolarPoint m p.1 p.2) - mfoldStream m G Ω 1

theorem polarUnit_neg (α : ℝ) : polarUnit (-α) = Complex.conjLIE (polarUnit α) := by
  apply Complex.ext <;> simp [polarUnit, Real.cos_neg, Real.sin_neg]

theorem polarUnit_pow_nat (n : ℕ) (θ : ℝ) :
    (polarUnit θ) ^ n = polarUnit ((n : ℝ) * θ) := by
  induction n with
  | zero => apply Complex.ext <;> simp [polarUnit]
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    rw [add_mul, one_mul, polarUnit_add]

theorem polarUnit_int_two_pi_div_pow {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    (polarUnit ((k : ℝ) * (2 * Real.pi / (m : ℝ)))) ^ m = 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [polarUnit_pow_nat]
  have harg : (m : ℝ) * ((k : ℝ) * (2 * Real.pi / (m : ℝ))) = (k : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [harg]
  apply Complex.ext
  · change Real.cos ((k : ℝ) * (2 * Real.pi)) = 1
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  · change Real.sin ((k : ℝ) * (2 * Real.pi)) = 0
    have h2 : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h2]
    exact Real.sin_int_mul_pi (2 * k)

theorem phaseM_conj (m : ℕ) (z : ℂ) : phaseM m (Complex.conjLIE z) = phaseM m z := by
  unfold phaseM
  have h : (Complex.conjLIE z) ^ m = Complex.conjLIE (z ^ m) := by
    simp only [Complex.conjLIE_apply, map_pow]
  rw [h]
  simp only [Complex.conjLIE_apply, Complex.conj_re]

theorem direction_conj (z : ℂ) : direction (Complex.conjLIE z) = Complex.conjLIE (direction z) := by
  simp only [direction, Complex.conjLIE_apply, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

theorem patchM_conj (m : ℕ) (G : ℝ → ℝ) (z : ℂ) :
    Complex.conjLIE z ∈ patchM m G ↔ z ∈ patchM m G := by
  simp only [patchM, mem_setOf_eq, patchRadiusM, Complex.conjLIE.norm_map,
    direction_conj, phaseM_conj]

theorem patchM_root_rot {m : ℕ} (hm : 1 ≤ m) (G : ℝ → ℝ) {a : ℂ} (ha : a ^ m = 1) (z : ℂ) :
    a * z ∈ patchM m G ↔ z ∈ patchM m G := by
  have hnorm : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one hm ha
  simp only [patchM, mem_setOf_eq, patchRadiusM, norm_mul, hnorm, one_mul,
    direction_mul_unit hnorm, phaseM_mul_root ha]

theorem mfoldStream_invariant {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) (Ω : ℝ)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (he : ∀ w, e w ∈ patchM m G ↔ w ∈ patchM m G) (z : ℂ) :
    mfoldStream m G Ω (e z) = mfoldStream m G Ω z := by
  have hps := patchStream_isometry_invariant (patchM m G) (patchM_isOpen hm hG).measurableSet e he z
  unfold mfoldStream
  have hrew : ∀ w : ℂ, (1 / (2 * Real.pi)) * (∫ u in patchM m G, Real.log ‖w - u‖) =
      patchStream (patchM m G) w := fun w => by unfold patchStream; ring
  rw [hrew (e z), hrew z, hps, e.norm_map]

theorem mfoldPolarStream_reflect {m : ℕ} (hm : 1 ≤ m) {G : ℝ → ℝ} (hG : Continuous G) (Ω : ℝ)
    (d y : ℝ) :
    mfoldPolarStream m G Ω (2 * Real.pi - d, y) = mfoldPolarStream m G Ω (d, y) := by
  let a := polarUnit (2 * Real.pi / (m : ℝ))
  have ha_pow : a ^ m = 1 := by
    simpa [a] using polarUnit_int_two_pi_div_pow hm 1
  have ha_norm : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one hm ha_pow
  let eRot := unitComplexRotation a ha_norm
  have hRot : ∀ w, eRot w ∈ patchM m G ↔ w ∈ patchM m G := fun w => by
    change a * w ∈ patchM m G ↔ w ∈ patchM m G
    exact patchM_root_rot hm G ha_pow w
  have hpt : mfoldPolarPoint m (2 * Real.pi - d) y =
      eRot (Complex.conjLIE (mfoldPolarPoint m d y)) := by
    change (Real.exp (-(y / (m : ℝ))) : ℂ) * polarUnit ((2 * Real.pi - d) / (m : ℝ)) =
      a * Complex.conjLIE ((Real.exp (-(y / (m : ℝ))) : ℂ) * polarUnit (d / (m : ℝ)))
    rw [Complex.conjLIE_apply, map_mul, Complex.conj_ofReal, ← Complex.conjLIE_apply,
      ← polarUnit_neg]
    have hsub : (2 * Real.pi - d) / (m : ℝ) = 2 * Real.pi / (m : ℝ) + (-(d / (m : ℝ))) := by ring
    rw [hsub, polarUnit_add]
    ring
  unfold mfoldPolarStream
  rw [hpt, mfoldStream_invariant hm hG Ω eRot hRot,
    mfoldStream_invariant hm hG Ω Complex.conjLIE (patchM_conj m G)]

theorem mfoldStream_constant_frontier_of_sector_eq {m : ℕ} (hm : 1 ≤ m)
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0) {Ω : ℝ}
    (hsec : ∀ d ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (d, G d) = 0) :
    ∀ z ∈ frontier (patchM m G), mfoldStream m G Ω z = mfoldStream m G Ω 1 := by
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2piPos : (0 : ℝ) < 2 * Real.pi / (m : ℝ) := by positivity
  -- Helper: any frontier point with arg ∈ [0, π/m] satisfies stream(w) = stream(1)
  have hfund : ∀ w ∈ frontier (patchM m G), ∀ θ : ℝ,
      0 ≤ θ → θ ≤ Real.pi / (m : ℝ) → w = (‖w‖ : ℂ) * polarUnit θ →
      mfoldStream m G Ω w = mfoldStream m G Ω 1 := by
    intro w hw θ hθ0 hθpi hw_eq
    have hn : ‖w‖ = patchRadiusM m G w := by rwa [patchM_frontier_eq hm hG] at hw
    have hnorm : 0 < ‖w‖ := hn ▸ Real.exp_pos _
    have hdir : direction w = polarUnit θ := by
      conv_lhs => rw [hw_eq]
      rw [direction_positive_mul hnorm, direction_unit (polarUnit_norm _)]
    have hmθ : (m : ℝ) * |θ| ≤ Real.pi := by
      rw [abs_of_nonneg hθ0]
      exact (mul_le_mul_of_nonneg_left hθpi hmPos.le).trans_eq (mul_div_cancel₀ Real.pi hmPos.ne')
    have hphase : phaseM m (direction w) = (m : ℝ) * θ := by
      rw [hdir, phaseM_polar hmθ, abs_of_nonneg hθ0]
    let d := (m : ℝ) * θ
    have hd0 : 0 ≤ d := mul_nonneg hmPos.le hθ0
    have hdpi : d ≤ Real.pi := by
      simpa [d, abs_of_nonneg hθ0] using hmθ
    have hw_pt : w = mfoldPolarPoint m d (G d) := by
      rw [hw_eq, hn, patchRadiusM, hphase]
      unfold mfoldPolarPoint
      have hdiv : d / (m : ℝ) = θ := mul_div_cancel_left₀ θ hmPos.ne'
      rw [hdiv, neg_div]
    rw [hw_pt]
    rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
    · rw [← hd_eq, hG0]
      unfold mfoldPolarPoint
      have h1 : (Real.exp (-(0 / (m : ℝ))) : ℂ) * polarUnit (0 / (m : ℝ)) = 1 := by
        apply Complex.ext <;> simp [polarUnit]
      rw [h1]
    · exact sub_eq_zero.mp (hsec d ⟨hd_pos, hdpi⟩)
  intro z hz
  have hn : ‖z‖ = patchRadiusM m G z := by rwa [patchM_frontier_eq hm hG] at hz
  have hz_rep : z = (‖z‖ : ℂ) * polarUnit (Complex.arg z) := by
    apply Complex.ext
    · rw [scaledPolar_re]; exact (Complex.norm_mul_cos_arg z).symm
    · rw [scaledPolar_im]; exact (Complex.norm_mul_sin_arg z).symm
  let step := 2 * Real.pi / (m : ℝ)
  let k : ℤ := ⌊Complex.arg z / step⌋
  let θ' : ℝ := Complex.arg z - (k : ℝ) * step
  have hθ'_lo : 0 ≤ θ' := by
    have hfl : (k : ℝ) ≤ Complex.arg z / step := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hfl h2piPos.le
    rw [div_mul_cancel₀ _ h2piPos.ne'] at hmul
    dsimp [θ']; linarith
  have hθ'_hi : θ' < step := by
    have hfl : Complex.arg z / step < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl h2piPos
    rw [div_mul_cancel₀ _ h2piPos.ne'] at hmul
    dsimp [θ']; linarith
  let a := polarUnit ((-k : ℤ) * step)
  have ha_pow : a ^ m = 1 := polarUnit_int_two_pi_div_pow hm (-k)
  have ha_norm : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one hm ha_pow
  let eRot := unitComplexRotation a ha_norm
  have hRot : ∀ w, eRot w ∈ patchM m G ↔ w ∈ patchM m G := fun w => by
    change a * w ∈ patchM m G ↔ w ∈ patchM m G
    exact patchM_root_rot hm G ha_pow w
  let w := eRot z
  have hw_front : w ∈ frontier (patchM m G) := (invariant_frontier eRot hRot z).2 hz
  have hw_norm : ‖w‖ = ‖z‖ := eRot.norm_map z
  have hw_rep : w = (‖w‖ : ℂ) * polarUnit θ' := by
    change a * z = (‖w‖ : ℂ) * polarUnit θ'
    rw [hw_norm]
    conv_lhs => rw [hz_rep]
    have hmul_c : a * ((‖z‖ : ℂ) * polarUnit (Complex.arg z)) =
        (‖z‖ : ℂ) * (a * polarUnit (Complex.arg z)) := by ring
    rw [hmul_c, ← polarUnit_add]
    congr 2
    push_cast [θ']
    ring
  rw [← mfoldStream_invariant hm hG Ω eRot hRot z]
  by_cases hhalf : θ' ≤ Real.pi / (m : ℝ)
  · exact hfund w hw_front θ' hθ'_lo hhalf hw_rep
  · push_neg at hhalf
    let a1 := polarUnit ((1 : ℤ) * step)
    have ha1_pow : a1 ^ m = 1 := polarUnit_int_two_pi_div_pow hm 1
    have ha1_norm : ‖a1‖ = 1 := norm_eq_one_of_pow_eq_one hm ha1_pow
    let eRot1 := unitComplexRotation a1 ha1_norm
    have hRot1 : ∀ u, eRot1 u ∈ patchM m G ↔ u ∈ patchM m G := fun u => by
      change a1 * u ∈ patchM m G ↔ u ∈ patchM m G
      exact patchM_root_rot hm G ha1_pow u
    let w' := eRot1 (Complex.conjLIE w)
    have hw'_front : w' ∈ frontier (patchM m G) :=
      (invariant_frontier eRot1 hRot1 _).2 ((invariant_frontier Complex.conjLIE (patchM_conj m G) w).2 hw_front)
    have hw'_norm : ‖w'‖ = ‖w‖ := by
      simp only [w', eRot1.norm_map, Complex.conjLIE.norm_map]
    have hw'_rep : w' = (‖w'‖ : ℂ) * polarUnit (step - θ') := by
      change a1 * Complex.conjLIE w = (‖w'‖ : ℂ) * polarUnit (step - θ')
      rw [hw'_norm]
      conv_lhs => rw [hw_rep]
      rw [Complex.conjLIE_apply, map_mul, Complex.conj_ofReal, ← Complex.conjLIE_apply,
        ← polarUnit_neg]
      have hmul_c : a1 * ((‖w‖ : ℂ) * polarUnit (-θ')) =
          (‖w‖ : ℂ) * (a1 * polarUnit (-θ')) := by ring
      rw [hmul_c, ← polarUnit_add]
      congr 2
      push_cast; ring
    have hstep_sub : step - θ' ≤ Real.pi / (m : ℝ) := by
      have h2 : step = Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by dsimp [step]; ring
      linarith
    rw [← mfoldStream_invariant hm hG Ω Complex.conjLIE (patchM_conj m G) w,
      ← mfoldStream_invariant hm hG Ω eRot1 hRot1 (Complex.conjLIE w)]
    exact hfund w' hw'_front (step - θ') (by linarith) hstep_sub hw'_rep

/-- Main sector-to-weak-Euler theorem for EVERY `m ≥ 1`:
the 1D fundamental-sector boundary equation `∀ d ∈ (0, π], mfoldPolarStream m G Ω (d, G d) = 0`
implies the full distributional 2D incompressible rotating weak Euler equation
`IsRotatingEulerWeak (patchM m G) Ω`. -/
theorem patchM_weakEuler_of_sector_eq {m : ℕ} (hm : 1 ≤ m)
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0)
    (hGpos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) {Ω : ℝ}
    (hsec : ∀ d ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (d, G d) = 0) :
    IsRotatingEulerWeak (patchM m G) Ω :=
  patchM_weakEuler_of_constant_stream hm hG (patchM_subset_unit_ball hm hG0 hGpos)
    (mfoldStream_constant_frontier_of_sector_eq hm hG hG0 hsec)

end
#print axioms patchM_conj
#print axioms mfoldPolarStream_reflect
#print axioms mfoldStream_constant_frontier_of_sector_eq
#print axioms patchM_weakEuler_of_sector_eq
end VortexM2
