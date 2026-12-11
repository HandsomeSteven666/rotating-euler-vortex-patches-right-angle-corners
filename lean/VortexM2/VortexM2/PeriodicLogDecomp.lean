import VortexM2.KernelBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Pi.Bounds

open Set
namespace VortexM2

/-- Smooth harmonic remainder `Q₀(v, α) = log(cosh v - cos α) - log((v² + α²)/2)`. -/
noncomputable def periodicLogRem (v α : ℝ) : ℝ :=
  Real.log (kernelN α v) - Real.log ((v ^ 2 + α ^ 2) / 2)

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => hd t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono left_mem_Ici hx hx)

private theorem sinh_ge_self_of_nonneg {v : ℝ} (hv : 0 ≤ v) : v ≤ Real.sinh v := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.sinh t - t)
    (f' := fun t => Real.cosh t - 1)
    (fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    (by simp) (fun t _ => by dsimp only; linarith [Real.one_le_cosh t]) hv
  dsimp only at h
  linarith

private theorem sinh_sub_self_le_cosh_sub_one {v : ℝ} :
    Real.sinh v - v ≤ Real.cosh v - 1 := by
  have h : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have he : Real.cosh v - Real.sinh v = Real.exp (-v) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

private theorem cosh_sub_one_ge_half_sq (v : ℝ) : v ^ 2 / 2 ≤ Real.cosh v - 1 := by
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cosh t - 1 - t ^ 2 / 2)
      (f' := fun t => Real.sinh t - t)
      (fun t => by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
        exact ((Real.hasDerivAt_cosh t).sub_const 1).sub h1)
      (by norm_num) (fun t ht => by dsimp only; linarith [sinh_ge_self_of_nonneg ht]) hx
    dsimp only at h
    linarith
  rcases le_total 0 v with hv | hv
  · exact hnonneg v hv
  · simpa [Real.cosh_neg] using hnonneg (-v) (by linarith)

private theorem two_cosh_sub_two_sub_sq_le_mul {v : ℝ} (hv : 0 ≤ v) :
    2 * (Real.cosh v - 1) - v ^ 2 ≤ v * (Real.cosh v - 1) := by
  let g  : ℝ → ℝ := fun t => (t - 2) * (Real.cosh t - 1) + t ^ 2
  let g1 : ℝ → ℝ := fun t => (Real.cosh t - 1) + (t - 2) * Real.sinh t + 2 * t
  let g2 : ℝ → ℝ := fun t => 2 * Real.sinh t + (t - 2) * Real.cosh t + 2
  have hg2 : ∀ t, 0 ≤ t → 0 ≤ g2 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := g2) (f' := fun u => 3 * Real.cosh u + (u - 2) * Real.sinh u)
      (fun u => by
        have h1 := (Real.hasDerivAt_sinh u).const_mul (2 : ℝ)
        have h2 := ((hasDerivAt_id u).sub_const (2 : ℝ)).mul (Real.hasDerivAt_cosh u)
        convert (h1.add h2).add_const (2 : ℝ) using 1
        simp only [id]; ring)
      (by norm_num [g2])
      (fun u hu => by
        have hsh0 : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
        have hcs : Real.sinh u < Real.cosh u := by
          have : Real.cosh u - Real.sinh u = Real.exp (-u) := by
            rw [Real.cosh_eq, Real.sinh_eq]; ring
          linarith [Real.exp_pos (-u)]
        have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
        dsimp only
        by_cases hu2 : 2 ≤ u
        · nlinarith
        · have : 0 ≤ u * Real.sinh u := mul_nonneg hu hsh0
          linarith)
      ht
  have hg1 : ∀ t, 0 ≤ t → 0 ≤ g1 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := g1) (f' := g2)
      (fun u => by
        have h1 := (Real.hasDerivAt_cosh u).sub_const (1 : ℝ)
        have h2 := ((hasDerivAt_id u).sub_const (2 : ℝ)).mul (Real.hasDerivAt_sinh u)
        have h3 := (hasDerivAt_id u).const_mul (2 : ℝ)
        convert (h1.add h2).add h3 using 1
        simp only [g2, id]; ring)
      (by norm_num [g1]) hg2 ht
  have hg : 0 ≤ g v :=
    nonneg_of_hasDerivAt_nonneg (f := g) (f' := g1)
      (fun u => by
        have h1 := ((hasDerivAt_id u).sub_const (2 : ℝ)).mul
          ((Real.hasDerivAt_cosh u).sub_const (1 : ℝ))
        have h2 := hasDerivAt_pow 2 u
        convert h1.add h2 using 1
        simp only [g1, id]; ring)
      (by norm_num [g]) hg1 hv
  dsimp [g] at hg
  linarith

private theorem sq_sub_two_one_sub_cos_bounds (α : ℝ) :
    0 ≤ α ^ 2 - 2 * (1 - Real.cos α) ∧ α ^ 2 - 2 * (1 - Real.cos α) ≤ α ^ 4 / 12 := by
  have hnonneg_case (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ a ^ 2 - 2 * (1 - Real.cos a) ∧ a ^ 2 - 2 * (1 - Real.cos a) ≤ a ^ 4 / 12 := by
    have h1 : ∀ t, 0 ≤ t → 0 ≤ t ^ 2 - 2 * (1 - Real.cos t) := fun t ht =>
      nonneg_of_hasDerivAt_nonneg (f := fun u => u ^ 2 - 2 * (1 - Real.cos u))
        (f' := fun u => 2 * (u - Real.sin u))
        (fun u => by
          convert (hasDerivAt_pow 2 u).sub
            (((Real.hasDerivAt_cos u).const_sub (1 : ℝ)).const_mul (2 : ℝ)) using 1; ring)
        (by norm_num) (fun u hu => by dsimp only; linarith [Real.sin_le hu]) ht
    have hh1 : ∀ t, 0 ≤ t → 0 ≤ t ^ 3 / 3 - 2 * t + 2 * Real.sin t := fun t ht =>
      nonneg_of_hasDerivAt_nonneg (f := fun u => u ^ 3 / 3 - 2 * u + 2 * Real.sin u)
        (f' := fun u => u ^ 2 - 2 * (1 - Real.cos u))
        (fun u => by
          have d1 : HasDerivAt (fun w : ℝ => w ^ 3 / 3) (u ^ 2) u := by
            convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
          have d2 := (hasDerivAt_id u).const_mul (2 : ℝ)
          have d3 := (Real.hasDerivAt_sin u).const_mul (2 : ℝ)
          convert (d1.sub d2).add d3 using 1; ring)
        (by norm_num) h1 ht
    have h2 : 0 ≤ a ^ 4 / 12 - a ^ 2 + 2 * (1 - Real.cos a) :=
      nonneg_of_hasDerivAt_nonneg (f := fun u => u ^ 4 / 12 - u ^ 2 + 2 * (1 - Real.cos u))
        (f' := fun u => u ^ 3 / 3 - 2 * u + 2 * Real.sin u)
        (fun u => by
          have d1 : HasDerivAt (fun w : ℝ => w ^ 4 / 12) (u ^ 3 / 3) u := by
            convert (hasDerivAt_pow 4 u).div_const (12 : ℝ) using 1; ring
          have d2 := hasDerivAt_pow 2 u
          have d3 := ((Real.hasDerivAt_cos u).const_sub (1 : ℝ)).const_mul (2 : ℝ)
          convert (d1.sub d2).add d3 using 1; ring)
        (by norm_num) hh1 ha
    exact ⟨h1 a ha, by linarith⟩
  rcases le_total 0 α with hα | hα
  · exact hnonneg_case α hα
  · have h := hnonneg_case (-α) (by linarith)
    rw [Real.cos_neg, neg_sq, show (-α) ^ 4 = α ^ 4 by ring] at h
    exact h

theorem kernelN_quad_minorant {v α : ℝ} (hα : |α| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * (v ^ 2 + α ^ 2) ≤ kernelN α v := by
  have h1 := cosh_sub_one_ge_half_sq v
  have h2 := Real.cos_le_one_sub_mul_cos_sq hα
  have hpi : 2 / Real.pi ^ 2 ≤ (1 : ℝ) / 2 := by
    have hgt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hv2 : (2 / Real.pi ^ 2) * v ^ 2 ≤ v ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hpi (sq_nonneg v)
    linarith
  unfold kernelN
  linarith

theorem periodicLogRem_hasDerivAt {v α : ℝ} (hα : α ≠ 0) (hαπ : |α| ≤ Real.pi) :
    HasDerivAt (fun t => periodicLogRem t α)
      (Real.sinh v / kernelN α v - 2 * v / (v ^ 2 + α ^ 2)) v := by
  have hsq : 0 < v ^ 2 + α ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_ne_zero hα)
  have hposN : 0 < kernelN α v :=
    lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2) hsq)
      (kernelN_quad_minorant hαπ)
  have hN : HasDerivAt (fun t => kernelN α t) (Real.sinh v) v :=
    (Real.hasDerivAt_cosh v).sub_const (Real.cos α)
  have hQ : HasDerivAt (fun t => (t ^ 2 + α ^ 2) / 2) v v := by
    convert (((hasDerivAt_pow 2 v).add_const (α ^ 2)).div_const (2 : ℝ)) using 1
    ring
  have h1 := (Real.hasDerivAt_log hposN.ne').comp v hN
  have h2 := (Real.hasDerivAt_log (div_pos hsq (by norm_num : (0 : ℝ) < 2)).ne').comp v hQ
  convert h1.sub h2 using 1
  field_simp [hposN.ne', hsq.ne']

theorem periodicLogRem_deriv_abs_le_two {v α : ℝ} (hα : α ≠ 0) (hαπ : |α| ≤ Real.pi) :
    |Real.sinh v / kernelN α v - 2 * v / (v ^ 2 + α ^ 2)| ≤ 2 := by
  have hnonneg_case (u : ℝ) (hu : 0 ≤ u) :
      |Real.sinh u / kernelN α u - 2 * u / (u ^ 2 + α ^ 2)| ≤ 2 := by
    have hsq : 0 < u ^ 2 + α ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hα)
    have hN : 0 < kernelN α u :=
      lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2) hsq)
        (kernelN_quad_minorant hαπ)
    have hden : 0 < (u ^ 2 + α ^ 2) * kernelN α u := mul_pos hsq hN
    have hsplit : Real.sinh u / kernelN α u - 2 * u / (u ^ 2 + α ^ 2) =
        (Real.sinh u - u) / kernelN α u
        - (u * (2 * (Real.cosh u - 1) - u ^ 2)) / ((u ^ 2 + α ^ 2) * kernelN α u)
        + (u * (α ^ 2 - 2 * (1 - Real.cos α))) / ((u ^ 2 + α ^ 2) * kernelN α u) := by
      field_simp [hN.ne', hsq.ne']
      unfold kernelN
      ring
    -- Piece 1: 0 ≤ (sinh u - u) / kernelN α u ≤ 1
    have hp1_lo : 0 ≤ (Real.sinh u - u) / kernelN α u :=
      div_nonneg (sub_nonneg.mpr (sinh_ge_self_of_nonneg hu)) hN.le
    have hp1_hi : (Real.sinh u - u) / kernelN α u ≤ 1 := by
      rw [div_le_one hN]
      have hc1 : Real.cosh u - 1 ≤ kernelN α u := by
        unfold kernelN; linarith [Real.cos_le_one α]
      exact sinh_sub_self_le_cosh_sub_one.trans hc1
    -- Piece 2: 0 ≤ u * (2 * (cosh u - 1) - u^2) / ((u^2 + α^2) * kernelN α u) ≤ 1
    have h2num_lo : 0 ≤ 2 * (Real.cosh u - 1) - u ^ 2 := by
      linarith [cosh_sub_one_ge_half_sq u]
    have hp2_lo : 0 ≤ (u * (2 * (Real.cosh u - 1) - u ^ 2)) / ((u ^ 2 + α ^ 2) * kernelN α u) :=
      div_nonneg (mul_nonneg hu h2num_lo) hden.le
    have hp2_hi : (u * (2 * (Real.cosh u - 1) - u ^ 2)) / ((u ^ 2 + α ^ 2) * kernelN α u) ≤ 1 := by
      rw [div_le_one hden]
      have hmul := mul_le_mul_of_nonneg_left (two_cosh_sub_two_sub_sq_le_mul hu) hu
      have hcu : 0 ≤ Real.cosh u - 1 := by linarith [Real.one_le_cosh u]
      have hc1 : Real.cosh u - 1 ≤ kernelN α u := by
        unfold kernelN; linarith [Real.cos_le_one α]
      have hsq' : u ^ 2 ≤ u ^ 2 + α ^ 2 := le_add_of_nonneg_right (sq_nonneg α)
      calc
        u * (2 * (Real.cosh u - 1) - u ^ 2)
            ≤ u * (u * (Real.cosh u - 1)) := hmul
        _ = u ^ 2 * (Real.cosh u - 1) := by ring
        _ ≤ (u ^ 2 + α ^ 2) * kernelN α u := mul_le_mul hsq' hc1 hcu hsq.le
    -- Piece 3: 0 ≤ u * (α^2 - 2*(1 - cos α)) / ((u^2 + α^2) * kernelN α u) ≤ 1
    obtain ⟨hcos_lo, hcos_hi⟩ := sq_sub_two_one_sub_cos_bounds α
    have hp3_lo : 0 ≤ (u * (α ^ 2 - 2 * (1 - Real.cos α))) / ((u ^ 2 + α ^ 2) * kernelN α u) :=
      div_nonneg (mul_nonneg hu hcos_lo) hden.le
    have hp3_hi : (u * (α ^ 2 - 2 * (1 - Real.cos α))) / ((u ^ 2 + α ^ 2) * kernelN α u) ≤ 1 := by
      rw [div_le_one hden]
      have hnum : u * (α ^ 2 - 2 * (1 - Real.cos α)) ≤ Real.pi / 24 * (u ^ 2 + α ^ 2) ^ 2 := by
        have h1 : u * (α ^ 2 - 2 * (1 - Real.cos α)) ≤ u * (α ^ 4 / 12) :=
          mul_le_mul_of_nonneg_left hcos_hi hu
        have h2 : u * |α| ≤ (u ^ 2 + α ^ 2) / 2 := by
          have := sq_nonneg (u - |α|)
          rw [sub_sq, sq_abs] at this
          linarith
        have h3 : α ^ 2 ≤ u ^ 2 + α ^ 2 := le_add_of_nonneg_left (sq_nonneg u)
        have h5 : u * (α ^ 4 / 12) = (u * |α|) * (|α| * α ^ 2) / 12 := by
          have habs : |α| ^ 2 = α ^ 2 := sq_abs α
          calc
            u * (α ^ 4 / 12) = u * (α ^ 2 * α ^ 2) / 12 := by ring
            _ = u * (|α| ^ 2 * α ^ 2) / 12 := by rw [habs]
            _ = (u * |α|) * (|α| * α ^ 2) / 12 := by ring
        rw [h5] at h1
        have h6 : |α| * α ^ 2 ≤ Real.pi * (u ^ 2 + α ^ 2) :=
          mul_le_mul hαπ h3 (sq_nonneg α) Real.pi_pos.le
        have h7 : (u * |α|) * (|α| * α ^ 2) ≤ ((u ^ 2 + α ^ 2) / 2) * (Real.pi * (u ^ 2 + α ^ 2)) :=
          mul_le_mul h2 h6 (mul_nonneg (abs_nonneg α) (sq_nonneg α)) (by positivity)
        linarith
      have hden_lo : (2 / Real.pi ^ 2) * (u ^ 2 + α ^ 2) ^ 2 ≤ (u ^ 2 + α ^ 2) * kernelN α u := by
        have := mul_le_mul_of_nonneg_left (kernelN_quad_minorant (v := u) hαπ) hsq.le
        linarith
      have hpi3 : Real.pi / 24 ≤ 2 / Real.pi ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        nlinarith [sq_nonneg Real.pi]
      have hscale : Real.pi / 24 * (u ^ 2 + α ^ 2) ^ 2 ≤ (2 / Real.pi ^ 2) * (u ^ 2 + α ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi3 (sq_nonneg _)
      exact hnum.trans (hscale.trans hden_lo)
    rw [hsplit, abs_le]
    constructor <;> linarith
  rcases le_total 0 v with hv | hv
  · exact hnonneg_case v hv
  · have h := hnonneg_case (-v) (by linarith)
    have heq : Real.sinh v / kernelN α v - 2 * v / (v ^ 2 + α ^ 2) =
        -(Real.sinh (-v) / kernelN α (-v) - 2 * (-v) / ((-v) ^ 2 + α ^ 2)) := by
      unfold kernelN
      rw [Real.sinh_neg, Real.cosh_neg]
      ring
    rw [heq, abs_neg]
    exact h

/-- Lemma `lem:elem-kernel`(ii): vertical displacement bound on `log(cosh v - cos α)`. -/
theorem log_kernelN_vertical_displacement {v₀ v₁ α : ℝ} (hα : α ≠ 0) (hαπ : |α| ≤ Real.pi) :
    |Real.log (kernelN α v₁) - Real.log (kernelN α v₀)| ≤
      2 * Real.log (1 + |v₁ - v₀| / |α|) + 2 * |v₁ - v₀| := by
  have hαp : 0 < |α| := abs_pos.mpr hα
  have hQ : |periodicLogRem v₁ α - periodicLogRem v₀ α| ≤ 2 * |v₁ - v₀| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => periodicLogRem t α)
        (f' := fun t => Real.sinh t / kernelN α t - 2 * t / (t ^ 2 + α ^ 2))
        (C := 2) (s := univ)
        (fun t _ => (periodicLogRem_hasDerivAt hα hαπ).hasDerivWithinAt)
        (fun t _ => by simpa only [Real.norm_eq_abs] using periodicLogRem_deriv_abs_le_two hα hαπ)
        convex_univ (mem_univ v₀) (mem_univ v₁)
  have hEuc_one (a b : ℝ) :
      Real.log ((b ^ 2 + α ^ 2) / 2) - Real.log ((a ^ 2 + α ^ 2) / 2) ≤
        2 * Real.log (1 + |b - a| / |α|) := by
    have ha : 0 < (a ^ 2 + α ^ 2) / 2 := by positivity
    have hb : 0 < (b ^ 2 + α ^ 2) / 2 := by positivity
    have hha : 0 < a ^ 2 + α ^ 2 := by positivity
    have hhb : 0 < b ^ 2 + α ^ 2 := by positivity
    have hsq_le : Real.sqrt (b ^ 2 + α ^ 2) ≤ Real.sqrt (a ^ 2 + α ^ 2) + |b - a| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _), ?_⟩
      have h1 : |a| ≤ Real.sqrt (a ^ 2 + α ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg α))
      have h2 : |b| ≤ |a| + |b - a| := by
        have := abs_add_le a (b - a)
        simpa [add_sub_cancel] using this
      have h3 : b ^ 2 ≤ (|a| + |b - a|) ^ 2 := by
        rw [← sq_abs b]
        exact pow_le_pow_left₀ (abs_nonneg b) h2 2
      have h4 : (Real.sqrt (a ^ 2 + α ^ 2) + |b - a|) ^ 2 =
          a ^ 2 + α ^ 2 + 2 * Real.sqrt (a ^ 2 + α ^ 2) * |b - a| + |b - a| ^ 2 := by
        rw [add_sq, Real.sq_sqrt hha.le]
      rw [h4]
      nlinarith [sq_abs a, abs_nonneg (b - a)]
    have hratio : Real.sqrt (b ^ 2 + α ^ 2) / Real.sqrt (a ^ 2 + α ^ 2) ≤ 1 + |b - a| / |α| := by
      have hsa : 0 < Real.sqrt (a ^ 2 + α ^ 2) := Real.sqrt_pos.mpr hha
      have hα_le : |α| ≤ Real.sqrt (a ^ 2 + α ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
      calc
        Real.sqrt (b ^ 2 + α ^ 2) / Real.sqrt (a ^ 2 + α ^ 2)
            ≤ (Real.sqrt (a ^ 2 + α ^ 2) + |b - a|) / Real.sqrt (a ^ 2 + α ^ 2) :=
          div_le_div_of_nonneg_right hsq_le hsa.le
        _ = 1 + |b - a| / Real.sqrt (a ^ 2 + α ^ 2) := by
          rw [add_div, div_self hsa.ne']
        _ ≤ 1 + |b - a| / |α| :=
          add_le_add_left (div_le_div_of_nonneg_left (abs_nonneg _) hαp hα_le) 1
    have hlog_sq : Real.log ((b ^ 2 + α ^ 2) / 2) - Real.log ((a ^ 2 + α ^ 2) / 2) =
        2 * Real.log (Real.sqrt (b ^ 2 + α ^ 2) / Real.sqrt (a ^ 2 + α ^ 2)) := by
      rw [← Real.log_div hb.ne' ha.ne',
        show ((b ^ 2 + α ^ 2) / 2) / ((a ^ 2 + α ^ 2) / 2) =
          (Real.sqrt (b ^ 2 + α ^ 2) / Real.sqrt (a ^ 2 + α ^ 2)) ^ 2 by
          rw [div_pow, Real.sq_sqrt hhb.le, Real.sq_sqrt hha.le, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)],
        Real.log_pow]
      ring
    rw [hlog_sq]
    have hrp : 0 < Real.sqrt (b ^ 2 + α ^ 2) / Real.sqrt (a ^ 2 + α ^ 2) :=
      div_pos (Real.sqrt_pos.mpr hhb) (Real.sqrt_pos.mpr hha)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hrp hratio) (by norm_num)
  have hEuc : |Real.log ((v₁ ^ 2 + α ^ 2) / 2) - Real.log ((v₀ ^ 2 + α ^ 2) / 2)| ≤
      2 * Real.log (1 + |v₁ - v₀| / |α|) := by
    rw [abs_le]
    refine ⟨?_, hEuc_one v₀ v₁⟩
    have h := hEuc_one v₁ v₀
    rw [abs_sub_comm] at h
    linarith
  have hdecomp : Real.log (kernelN α v₁) - Real.log (kernelN α v₀) =
      (Real.log ((v₁ ^ 2 + α ^ 2) / 2) - Real.log ((v₀ ^ 2 + α ^ 2) / 2)) +
      (periodicLogRem v₁ α - periodicLogRem v₀ α) := by
    unfold periodicLogRem; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hEuc hQ)

/-- Lemma `lem:elem-kernel`(iii) first part: `U(s, y) ≤ 3 + 2/s` for all `0 < s ≤ π` and `y ∈ ℝ`. -/
theorem kernelU_le_three_add_two_div {s y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi) :
    kernelU s y ≤ 3 + 2 / s := by
  have hQ := periodicLogRem_deriv_abs_le_two (v := y) (α := s) hs.ne' (by rwa [abs_of_pos hs])
  have hfrac : 2 * y / (y ^ 2 + s ^ 2) ≤ 1 / s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [sq_nonneg (y - s)]
  have h1 : 1 / s ≤ 2 / s := div_le_div_of_nonneg_right (by norm_num) hs.le
  unfold kernelU
  linarith [(abs_le.mp hQ).2]

#print axioms periodicLogRem_deriv_abs_le_two
#print axioms log_kernelN_vertical_displacement
#print axioms kernelU_le_three_add_two_div
end VortexM2
