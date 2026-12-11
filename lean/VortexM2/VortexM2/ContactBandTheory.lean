import VortexM2.Tier1HighSymmetryClosure

/-!
# Contact-Band Schauder Theory for `m ∈ {5, 6, 7, 8}` (`sec:contact-band`, 1A Pure 3 Axioms)

Formalizes the core analytic lemmas of Section 5 (`sec5_contact_band.tex`) in pure 3-axiom Lean:
1. `Qb` positivity and strict decrease on `(0, ∞)` (`eq:F-Q-def`--`eq:Q-prime`).
2. `uniform_output_bound_kernel` and `uniform_output_bound_root` (Lemma `lem:uniform-output-bound`).
3. `columnwise_negative_part_bound` (Lemma `lem:columnwise`).
4. `mixed_endpoint_lower_contact` and `mixed_endpoint_upper_contact` (Lemma `lem:mixed-cell`).
5. `deriv_cell_log_enclosure` (Proposition `prop:deriv-cell` (iii)).
6. `contact_band_remove_clipping` (Theorem `thm:contact-schauder` Step 5: contact propagation and
   removal of lower/upper clipping).
-/

namespace VortexM2

open Set

/-! ### 1. The normalized flux quotient `Q_b(t) = (1 - exp(-b t)) / (b t)` -/

noncomputable def Qb (b t : ℝ) : ℝ :=
  if t = 0 then 1 else (1 - Real.exp (-(b * t))) / (b * t)

theorem Qb_of_pos {b t : ℝ} (ht : 0 < t) :
    Qb b t = (1 - Real.exp (-(b * t))) / (b * t) := by
  simp [Qb, ht.ne']

theorem Qb_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : 0 < Qb b t := by
  rw [Qb_of_pos ht]
  have hbt : 0 < b * t := mul_pos hb ht
  have hexp : Real.exp (-(b * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (by linarith) hbt

theorem Qb_strictAntiOn {b : ℝ} (hb : 0 < b) : StrictAntiOn (Qb b) (Ioi 0) := by
  have haux : StrictAntiOn (fun u : ℝ => (1 - Real.exp (-u)) / u) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro u hu
      have hu0 : u ≠ 0 := (show (0 : ℝ) < u from hu).ne'
      exact (((continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt).div
        continuousAt_id hu0)).continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hu0 : (0 : ℝ) < u := hu
      have hderiv : HasDerivAt (fun x : ℝ => (1 - Real.exp (-x)) / x)
          ((Real.exp (-u) * u - (1 - Real.exp (-u)) * 1) / u ^ 2) u := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
          have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
          simpa using (hasDerivAt_const u (1 : ℝ)).sub this
        simpa using h1.div (hasDerivAt_id u) hu0.ne'
      rw [hderiv.deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hu0)
      have hlt : 1 + u < Real.exp u := by
        have h := Real.add_one_lt_exp hu0.ne'
        linarith
      have hmul : (1 + u) * Real.exp (-u) < 1 := by
        have h := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-u))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
        exact h
      linarith
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Qb_of_pos ht₁, Qb_of_pos ht₂]
  exact haux (mul_pos hb ht₁) (mul_pos hb ht₂) (mul_lt_mul_of_pos_left hlt hb)

theorem Qb_antitoneOn_Ici {b : ℝ} (hb : 0 < b) : AntitoneOn (Qb b) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t₁ from ht₁) with rfl | ht₁_pos
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t₂ from ht₂) with rfl | ht₂_pos
    · exact le_rfl
    · simp only [Qb, ↓reduceIte, ht₂_pos.ne']
      have hbt : 0 < b * t₂ := mul_pos hb ht₂_pos
      rw [div_le_one hbt]
      have h := Real.add_one_le_exp (-(b * t₂))
      linarith
  · have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (Qb_strictAntiOn hb ht₁_pos ht₂_pos hlt).le

/-! ### 2. Uniform output height bound (Lemma `lem:uniform-output-bound`) -/

noncomputable def uniformDM (M : ℝ) : ℝ :=
  2 * M + 2 * Real.log 2 - 2 * Real.log (1 - Real.exp (-1))

noncomputable def uniformBM (b M : ℝ) : ℝ :=
  max (M + 1) (2 * uniformDM M / Qb b M)

theorem uniformDM_pos {M : ℝ} (hM : 0 < M) : 0 < uniformDM M := by
  unfold uniformDM
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1m_pos : 0 < 1 - Real.exp (-1) := by linarith
  have h1m_lt1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hlog1m : Real.log (1 - Real.exp (-1)) < 0 := Real.log_neg h1m_pos h1m_lt1
  linarith

/-- Pointwise kernel upper bound in Lemma `lem:uniform-output-bound`:
for `0 ≤ y ≤ M` and `t ≥ M + 1`, `W^full(x, t; θ, y) ≤ D_M`. -/
theorem uniform_output_bound_kernel {M x t θ y : ℝ}
    (hy0 : 0 ≤ y) (hyM : y ≤ M) (ht : M + 1 ≤ t)
    (hnum_pos : 0 < Real.cosh y + Real.cos θ) :
    t + Real.log ((Real.cosh y + Real.cos θ) / (Real.cosh (t - y) - Real.cos (x - θ))) ≤
      uniformDM M := by
  have hty : 1 ≤ t - y := by linarith
  have hnum_le : Real.cosh y + Real.cos θ ≤ 2 * Real.exp y := by
    have h1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have h2 : Real.cosh y = (Real.exp y + Real.exp (-y)) / 2 := Real.cosh_eq y
    have h3 : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
    have h4 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy0
    linarith
  have hden_ge : Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2 ≤
      Real.cosh (t - y) - Real.cos (x - θ) := by
    have h1 : Real.cos (x - θ) ≤ 1 := Real.cos_le_one (x - θ)
    have h2 : Real.cosh (t - y) - 1 =
        Real.exp (t - y) * (1 - Real.exp (-(t - y))) ^ 2 / 2 := by
      rw [Real.cosh_eq]
      have hmul : Real.exp (t - y) * Real.exp (-(t - y)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul2 : Real.exp (t - y) * (Real.exp (-(t - y))) ^ 2 = Real.exp (-(t - y)) := by
        calc Real.exp (t - y) * (Real.exp (-(t - y))) ^ 2
            = (Real.exp (t - y) * Real.exp (-(t - y))) * Real.exp (-(t - y)) := by ring
          _ = Real.exp (-(t - y)) := by rw [hmul, one_mul]
      linarith [show Real.exp (t - y) * (1 - Real.exp (-(t - y))) ^ 2 / 2 =
          Real.exp (t - y) / 2 - Real.exp (t - y) * Real.exp (-(t - y)) +
          Real.exp (t - y) * (Real.exp (-(t - y))) ^ 2 / 2 by ring, hmul, hmul2]
    have h3 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(t - y)) := by
      have := Real.exp_le_exp.mpr (show -(t - y) ≤ -1 by linarith)
      linarith
    have h1m_pos : 0 ≤ 1 - Real.exp (-1) := by
      have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
      linarith
    have hsq : (1 - Real.exp (-1)) ^ 2 ≤ (1 - Real.exp (-(t - y))) ^ 2 :=
      pow_le_pow_left₀ h1m_pos h3 2
    have h4 : Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2 ≤
        Real.exp (t - y) * (1 - Real.exp (-(t - y))) ^ 2 / 2 := by
      have he : 0 ≤ Real.exp (t - y) / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (t - y)).le]
    linarith
  have h1m_pos : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
    linarith
  have hden_pos : 0 < Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2 := by positivity
  have hratio_le : (Real.cosh y + Real.cos θ) / (Real.cosh (t - y) - Real.cos (x - θ)) ≤
      (2 * Real.exp y) / (Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2) := by
    apply div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hratio_pos : 0 < (Real.cosh y + Real.cos θ) / (Real.cosh (t - y) - Real.cos (x - θ)) :=
    div_pos hnum_pos (lt_of_lt_of_le hden_pos hden_ge)
  have hlog_le := Real.log_le_log hratio_pos hratio_le
  have hlog_rhs : Real.log ((2 * Real.exp y) / (Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2)) =
      2 * y - t + 2 * Real.log 2 - 2 * Real.log (1 - Real.exp (-1)) := by
    have hrewrite : (2 * Real.exp y) / (Real.exp (t - y) * (1 - Real.exp (-1)) ^ 2 / 2) =
        ((2 : ℝ) ^ 2 * Real.exp (2 * y - t)) / (1 - Real.exp (-1)) ^ 2 := by
      rw [Real.exp_sub, Real.exp_sub]
      have he : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
      have het : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have h2y : Real.exp (2 * y) = Real.exp y * Real.exp y := by
        rw [← Real.exp_add]; ring_nf
      rw [h2y]
      field_simp
      ring
    rw [hrewrite, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hlog_rhs] at hlog_le
  unfold uniformDM
  linarith

/-- Root-map uniform output bound (Lemma `lem:uniform-output-bound`):
if `t ↦ F(t)` is strictly decreasing on `(0, ∞)`, `A > 0`, `0 < gx ≤ M`,
`F(B_M) ≤ (D_M / B_M) * A`, and `F(R_gx) = A * Q_b(gx)`, then `R_gx < B_M`. -/
theorem uniform_output_bound_root {b M A gx R_gx : ℝ} {F : ℝ → ℝ}
    (hb : 0 < b) (hM : 0 < M) (hA : 0 < A) (hgx0 : 0 < gx) (hgxM : gx ≤ M)
    (hR0 : 0 < R_gx)
    (hF_anti : StrictAntiOn F (Ioi 0))
    (hF_BM : F (uniformBM b M) ≤ (uniformDM M / uniformBM b M) * A)
    (hroot : F R_gx = A * Qb b gx) :
    R_gx < uniformBM b M := by
  have hQ_pos : 0 < Qb b M := Qb_pos hb hM
  have hDM_pos : 0 < uniformDM M := uniformDM_pos hM
  have hBM_ge1 : M + 1 ≤ uniformBM b M := le_max_left _ _
  have hBM_ge2 : 2 * uniformDM M / Qb b M ≤ uniformBM b M := le_max_right _ _
  have hBM_pos : 0 < uniformBM b M := by linarith
  have hratio : uniformDM M / uniformBM b M ≤ Qb b M / 2 := by
    rw [div_le_div_iff₀ hBM_pos (by norm_num : (0 : ℝ) < 2)]
    have h := (div_le_iff₀ hQ_pos).mp hBM_ge2
    linarith
  have hQ_le : Qb b M ≤ Qb b gx := Qb_antitoneOn_Ici hb hgx0.le hM.le hgxM
  have hF_lt : F (uniformBM b M) < F R_gx := by
    rw [hroot]
    have h1 : (uniformDM M / uniformBM b M) * A ≤ (Qb b M / 2) * A :=
      mul_le_mul_of_nonneg_right hratio hA.le
    have h2 : (Qb b M / 2) * A < A * Qb b M := by nlinarith
    have h3 : A * Qb b M ≤ A * Qb b gx := mul_le_mul_of_nonneg_left hQ_le hA.le
    linarith
  by_contra hge
  push_neg at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [heq] at hF_lt; exact lt_irrefl _ hF_lt
  · exact not_lt_of_ge (hF_anti hBM_pos hR0 hlt).le hF_lt

/-! ### 3. Columnwise negative-part source quantifier (Lemma `lem:columnwise`) -/

/-- Abstract form of Lemma `lem:columnwise`: if `J(G) - J(ℓ) = P_lo - N_lo` and
`J(u) - J(G) = P_hi - N_hi` with `0 ≤ P_lo, P_hi` and `N_lo, N_hi ≤ N_minus`, then
`J(ℓ) - N_minus ≤ J(G) ≤ J(u) + N_minus`. -/
theorem columnwise_negative_part_bound {J_ell J_G J_u P_lo N_lo P_hi N_hi N_minus : ℝ}
    (hlo : J_G - J_ell = P_lo - N_lo) (hhi : J_u - J_G = P_hi - N_hi)
    (hPlo : 0 ≤ P_lo) (hPhi : 0 ≤ P_hi)
    (hNlo : N_lo ≤ N_minus) (hNhi : N_hi ≤ N_minus) :
    J_ell - N_minus ≤ J_G ∧ J_G ≤ J_u + N_minus := by
  constructor <;> linarith

/-! ### 4. Mixed-endpoint interval reduction (Lemma `lem:mixed-cell`) -/

/-- Lemma `lem:mixed-cell` (i): lower-wall mixed-endpoint test implies `H_b(d, ℓ(d)) > 0`
for every `d ∈ [a, c]`. -/
theorem mixed_endpoint_lower_contact
    {b a c d A : ℝ} {ell : ℝ → ℝ} {Psi : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hd_lo : a ≤ d) (hd_hi : d ≤ c)
    (hell_mono : MonotoneOn ell (Icc a c))
    (hell_pos : ∀ s ∈ Icc a c, 0 < ell s)
    (hA_nn : 0 ≤ A)
    (hF_inc_d : ∀ t > 0, MonotoneOn (fun s => Psi s t / t) (Icc a c))
    (hF_dec_t : ∀ s ∈ Icc a c, AntitoneOn (fun t => Psi s t / t) (Ioi 0))
    (htest : 0 < Psi a (ell c) - (ell c * Qb b (ell a)) * A) :
    0 < Psi d (ell d) - A * (ell d * Qb b (ell d)) := by
  have ha_mem : a ∈ Icc a c := ⟨le_rfl, hd_lo.trans hd_hi⟩
  have hd_mem : d ∈ Icc a c := ⟨hd_lo, hd_hi⟩
  have hc_mem : c ∈ Icc a c := ⟨hd_lo.trans hd_hi, le_rfl⟩
  have hella : 0 < ell a := hell_pos a ha_mem
  have helld : 0 < ell d := hell_pos d hd_mem
  have hellc : 0 < ell c := hell_pos c hc_mem
  have h1 : ell a ≤ ell d := hell_mono ha_mem hd_mem hd_lo
  have h2 : ell d ≤ ell c := hell_mono hd_mem hc_mem hd_hi
  have hF1 : Psi a (ell c) / ell c ≤ Psi d (ell c) / ell c :=
    hF_inc_d (ell c) hellc ha_mem hd_mem hd_lo
  have hF2 : Psi d (ell c) / ell c ≤ Psi d (ell d) / ell d :=
    hF_dec_t d hd_mem helld hellc h2
  have hQ : Qb b (ell d) ≤ Qb b (ell a) :=
    Qb_antitoneOn_Ici hb hella.le helld.le h1
  have hquot_pos : 0 < Psi a (ell c) / ell c - A * Qb b (ell a) := by
    have := div_pos htest hellc
    have hrew : (Psi a (ell c) - ell c * Qb b (ell a) * A) / ell c =
        Psi a (ell c) / ell c - A * Qb b (ell a) := by field_simp; ring
    linarith
  have hquot_d : 0 < Psi d (ell d) / ell d - A * Qb b (ell d) := by
    have hAQ : A * Qb b (ell d) ≤ A * Qb b (ell a) := mul_le_mul_of_nonneg_left hQ hA_nn
    linarith
  have hmul := mul_pos hquot_d helld
  have hrew : (Psi d (ell d) / ell d - A * Qb b (ell d)) * ell d =
      Psi d (ell d) - A * (ell d * Qb b (ell d)) := by field_simp; ring
  linarith

/-- Lemma `lem:mixed-cell` (ii): upper-wall mixed-endpoint test implies `H_b(d, u(d)) < 0`
for every `d ∈ [a, c]`. -/
theorem mixed_endpoint_upper_contact
    {b a c d A : ℝ} {u : ℝ → ℝ} {Psi : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hd_lo : a ≤ d) (hd_hi : d ≤ c)
    (hu_mono : MonotoneOn u (Icc a c))
    (hu_pos : ∀ s ∈ Icc a c, 0 < u s)
    (hA_nn : 0 ≤ A)
    (hF_inc_d : ∀ t > 0, MonotoneOn (fun s => Psi s t / t) (Icc a c))
    (hF_dec_t : ∀ s ∈ Icc a c, AntitoneOn (fun t => Psi s t / t) (Ioi 0))
    (htest : Psi c (u a) - (u a * Qb b (u c)) * A < 0) :
    Psi d (u d) - A * (u d * Qb b (u d)) < 0 := by
  have ha_mem : a ∈ Icc a c := ⟨le_rfl, hd_lo.trans hd_hi⟩
  have hd_mem : d ∈ Icc a c := ⟨hd_lo, hd_hi⟩
  have hc_mem : c ∈ Icc a c := ⟨hd_lo.trans hd_hi, le_rfl⟩
  have hua : 0 < u a := hu_pos a ha_mem
  have hud : 0 < u d := hu_pos d hd_mem
  have huc : 0 < u c := hu_pos c hc_mem
  have h1 : u a ≤ u d := hu_mono ha_mem hd_mem hd_lo
  have h2 : u d ≤ u c := hu_mono hd_mem hc_mem hd_hi
  have hF1 : Psi d (u d) / u d ≤ Psi d (u a) / u a :=
    hF_dec_t d hd_mem hua hud h1
  have hF2 : Psi d (u a) / u a ≤ Psi c (u a) / u a :=
    hF_inc_d (u a) hua hd_mem hc_mem hd_hi
  have hQ : Qb b (u c) ≤ Qb b (u d) :=
    Qb_antitoneOn_Ici hb hud.le huc.le h2
  have hquot_neg : Psi c (u a) / u a - A * Qb b (u c) < 0 := by
    have := div_neg_of_neg_of_pos htest hua
    have hrew : (Psi c (u a) - u a * Qb b (u c) * A) / u a =
        Psi c (u a) / u a - A * Qb b (u c) := by field_simp; ring
    linarith
  have hquot_d : Psi d (u d) / u d - A * Qb b (u d) < 0 := by
    have hAQ : A * Qb b (u c) ≤ A * Qb b (u d) := mul_le_mul_of_nonneg_left hQ hA_nn
    linarith
  have hmul := mul_neg_of_neg_of_pos hquot_d hud
  have hrew : (Psi d (u d) / u d - A * Qb b (u d)) * u d =
      Psi d (u d) - A * (u d * Qb b (u d)) := by field_simp; ring
  linarith

/-! ### 5. Logarithmic-derivative contact cell test (Proposition `prop:deriv-cell` (iii)) -/

theorem deriv_cell_log_enclosure {a d0 c q M : ℝ} {Q : ℝ → ℝ}
    (ha : 0 < a) (hd0_lo : a ≤ d0) (_hd0_hi : d0 ≤ c) (hM : 0 ≤ M)
    (hQ0 : q ≤ Q d0)
    (hLip : ∀ d ∈ Icc a c, |Q d - Q d0| ≤ M * |Real.log (d / d0)|)
    (htest : 0 < q - M * max (Real.log (d0 / a)) (Real.log (c / d0))) :
    ∀ d ∈ Icc a c, 0 < Q d := by
  intro d hd
  have hd0_pos : 0 < d0 := lt_of_lt_of_le ha hd0_lo
  have hd_pos : 0 < d := lt_of_lt_of_le ha hd.1
  have hlog_le : |Real.log (d / d0)| ≤ max (Real.log (d0 / a)) (Real.log (c / d0)) := by
    rcases le_total d d0 with hle | hge
    · have h1 : d / d0 ≤ 1 := (div_le_one hd0_pos).mpr hle
      have hneg : Real.log (d / d0) ≤ 0 := Real.log_nonpos (div_pos hd_pos hd0_pos).le h1
      rw [abs_of_nonpos hneg, ← Real.log_inv, inv_div]
      exact le_trans (Real.log_le_log (div_pos hd0_pos hd_pos)
        (div_le_div_of_nonneg_left hd0_pos.le ha hd.1)) (le_max_left _ _)
    · have h1 : 1 ≤ d / d0 := (one_le_div hd0_pos).mpr hge
      have hnn : 0 ≤ Real.log (d / d0) := Real.log_nonneg h1
      rw [abs_of_nonneg hnn]
      exact le_trans (Real.log_le_log (div_pos hd_pos hd0_pos)
        (div_le_div_of_nonneg_right hd.2 hd0_pos.le)) (le_max_right _ _)
  have hstep := hLip d hd
  have habs : Q d0 - Q d ≤ |Q d - Q d0| := by
    have := neg_le_abs (Q d - Q d0); linarith
  have hmul : M * |Real.log (d / d0)| ≤ M * max (Real.log (d0 / a)) (Real.log (c / d0)) :=
    mul_le_mul_of_nonneg_left hlog_le hM
  linarith

/-! ### 6. Contact propagation & removal of clipping (Theorem `thm:contact-schauder` Step 5) -/

/-- Theorem `thm:contact-schauder` Step 5: for any clipped fixed point `G` in the contact band
`[ℓ, u]` on `[0, π]`, strict contact signs on `ℓ` and `u` force `ℓ(d) < G(d) < u(d)` and
`G(d) = R_G(d)` for every `d ∈ (0, π]`. -/
theorem contact_band_remove_clipping {L : ℝ}
    {ell u G R_G : ℝ → ℝ}
    (hell_cont : ContinuousOn ell (Icc 0 L))
    (hu_cont : ContinuousOn u (Icc 0 L))
    (hell0 : ell 0 = 0)
    (hG_pos : ∀ d ∈ Ioc 0 L, 0 < G d)
    (hG_mono : MonotoneOn G (Icc 0 L))
    (hG_band : ∀ d ∈ Icc 0 L, ell d ≤ G d ∧ G d ≤ u d)
    (hR_mono : MonotoneOn R_G (Ioc 0 L))
    (hclip : ∀ d ∈ Ioc 0 L,
      G d = min (sInf (u '' Icc d L)) (max (sSup (ell '' Icc 0 d)) (R_G d)))
    (hcontact_lo : ∀ s ∈ Ioc 0 L, G s = ell s → ell s < R_G s)
    (hcontact_hi : ∀ s ∈ Ioc 0 L, G s = u s → R_G s < u s) :
    ∀ d ∈ Ioc 0 L, ell d < G d ∧ G d < u d ∧ G d = R_G d := by
  have hlo_lt : ∀ d ∈ Ioc 0 L, sSup (ell '' Icc 0 d) < R_G d := by
    intro d hd
    have hcomp : IsCompact (Icc 0 d) := isCompact_Icc
    have hne : (Icc 0 d).Nonempty := ⟨0, le_rfl, hd.1.le⟩
    have hsub : Icc 0 d ⊆ Icc 0 L := Icc_subset_Icc_right hd.2
    obtain ⟨s, hs_mem, hs_max⟩ := hcomp.exists_isMaxOn hne (hell_cont.mono hsub)
    have hsup_eq : sSup (ell '' Icc 0 d) = ell s := by
      apply le_antisymm
      · apply csSup_le (hne.image ell)
        rintro _ ⟨t, ht, rfl⟩
        exact hs_max ht
      · exact le_csSup ((hcomp.image_of_continuousOn (hell_cont.mono hsub)).bddAbove)
          ⟨s, hs_mem, rfl⟩
    by_contra hle
    push_neg at hle
    have hGd_le : G d ≤ sSup (ell '' Icc 0 d) := by
      have h1 := hclip d hd
      rw [max_eq_left hle] at h1
      rw [h1]
      exact min_le_right _ _
    have hGd_ge : sSup (ell '' Icc 0 d) ≤ G d := by
      rw [hsup_eq]
      exact (hG_band s (hsub hs_mem)).1.trans (hG_mono (hsub hs_mem) ⟨hd.1.le, hd.2⟩ hs_mem.2)
    have hGd_eq : G d = ell s := le_antisymm (hGd_le.trans_eq hsup_eq) (hsup_eq ▸ hGd_ge)
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_mem.1 with rfl | hpos
      · linarith [hG_pos d hd, hell0]
      · exact hpos
    have hGs_eq : G s = ell s :=
      le_antisymm ((hG_mono (hsub hs_mem) ⟨hd.1.le, hd.2⟩ hs_mem.2).trans_eq hGd_eq)
        (hG_band s (hsub hs_mem)).1
    have hRs_gt : ell s < R_G s := hcontact_lo s ⟨hs_pos, hs_mem.2.trans hd.2⟩ hGs_eq
    have hRd_ge : R_G s ≤ R_G d := hR_mono ⟨hs_pos, hs_mem.2.trans hd.2⟩ hd hs_mem.2
    linarith
  have hhi_gt : ∀ d ∈ Ioc 0 L, R_G d < sInf (u '' Icc d L) := by
    intro d hd
    have hcomp : IsCompact (Icc d L) := isCompact_Icc
    have hne : (Icc d L).Nonempty := ⟨d, le_rfl, hd.2⟩
    have hsub : Icc d L ⊆ Icc 0 L := Icc_subset_Icc_left hd.1.le
    obtain ⟨s, hs_mem, hs_min⟩ := hcomp.exists_isMinOn hne (hu_cont.mono hsub)
    have hinf_eq : sInf (u '' Icc d L) = u s := by
      apply le_antisymm
      · exact csInf_le ((hcomp.image_of_continuousOn (hu_cont.mono hsub)).bddBelow)
          ⟨s, hs_mem, rfl⟩
      · apply le_csInf (hne.image u)
        rintro _ ⟨t, ht, rfl⟩
        exact hs_min ht
    by_contra hge
    push_neg at hge
    have hGd_ge : sInf (u '' Icc d L) ≤ G d := by
      have h1 := hclip d hd
      have hmax_ge : sInf (u '' Icc d L) ≤ max (sSup (ell '' Icc 0 d)) (R_G d) :=
        hge.trans (le_max_right _ _)
      rw [h1, min_eq_left hmax_ge]
    have hGd_le : G d ≤ sInf (u '' Icc d L) := by
      rw [hinf_eq]
      exact (hG_mono ⟨hd.1.le, hd.2⟩ (hsub hs_mem) hs_mem.1).trans (hG_band s (hsub hs_mem)).2
    have hGd_eq : G d = u s := le_antisymm (hGd_le.trans_eq hinf_eq) (hinf_eq ▸ hGd_ge)
    have hs_pos : 0 < s := lt_of_lt_of_le hd.1 hs_mem.1
    have hGs_eq : G s = u s :=
      le_antisymm (hG_band s (hsub hs_mem)).2
        (hGd_eq ▸ hG_mono ⟨hd.1.le, hd.2⟩ (hsub hs_mem) hs_mem.1)
    have hRs_lt : R_G s < u s := hcontact_hi s ⟨hs_pos, hs_mem.2⟩ hGs_eq
    have hRd_le : R_G d ≤ R_G s := hR_mono hd ⟨hs_pos, hs_mem.2⟩ hs_mem.1
    linarith
  intro d hd
  have h1 := hlo_lt d hd
  have h2 := hhi_gt d hd
  have hG_eq : G d = R_G d := by
    rw [hclip d hd, max_eq_right h1.le, min_eq_right h2.le]
  have hell_le_sup : ell d ≤ sSup (ell '' Icc 0 d) := by
    have hcomp : IsCompact (Icc 0 d) := isCompact_Icc
    exact le_csSup ((hcomp.image_of_continuousOn
      (hell_cont.mono (Icc_subset_Icc_right hd.2))).bddAbove) ⟨d, ⟨hd.1.le, le_rfl⟩, rfl⟩
  have hinf_le_u : sInf (u '' Icc d L) ≤ u d := by
    have hcomp : IsCompact (Icc d L) := isCompact_Icc
    exact csInf_le ((hcomp.image_of_continuousOn
      (hu_cont.mono (Icc_subset_Icc_left hd.1.le))).bddBelow) ⟨d, ⟨le_rfl, hd.2⟩, rfl⟩
  exact ⟨by linarith, by linarith, hG_eq⟩

#print axioms Qb_pos
#print axioms Qb_strictAntiOn
#print axioms uniform_output_bound_kernel
#print axioms uniform_output_bound_root
#print axioms columnwise_negative_part_bound
#print axioms mixed_endpoint_lower_contact
#print axioms mixed_endpoint_upper_contact
#print axioms deriv_cell_log_enclosure
#print axioms contact_band_remove_clipping
end VortexM2
