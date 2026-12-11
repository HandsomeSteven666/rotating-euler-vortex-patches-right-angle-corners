import VortexM2.ContactBandTheory

/-!
# Uniform Analytic Endpoint Tail on `(0, exp(-20)]` and Global Bounds for `m ∈ {5, 6, 7, 8}`

Pure 3-axiom formalization of Theorem `thm:endpoint-tail-m5-8` and `eq:m5-8-global-bounds`
from `sec5_contact_band.tex`:
1. Quantitative exponential enclosures `exp(-10) < 1/20000` and `exp(-20) > 2.06115360e-9`,
   certifying strict overlap `d_* < exp(-20)` for all four cases `m = 5, 6, 7, 8`.
2. Elementary quadratic exponential bound `0 ≤ d - (1 - exp(-b d))/b ≤ b d² / 2` and diagonal
   enclosure `-1/8 - D_* < H_b(d, d) / d² < 1/120 + D_*` with `D_* = 2432 / 19625`.
3. Positive vertical slope lower bound `B_G(d, t) > (32 / 25) d` (`eq:tail-B-lower`).
4. Vertical ODE integration closure yielding exact rational margins
   `H_b(d, t_-) / d² > 1071919 / 157000000 > 1/200` and
   `H_b(d, t_+) / d² < -(32587283 / 294375000) < -1/10`.
5. Global height, flux, and angular-velocity bounds for `m ∈ {5, 6, 7, 8}`:
   `b M ≤ 16/25 < log 2`, `0 < A < m/4`, `1/4 < 1/2 - A/m < 1/2`.
-/

namespace VortexM2

open Set

/-! ### 1. Quantitative bounds on `exp(-10)` and `exp(-20)` and overlap with `d_*` -/

theorem exp_neg_ten_lt_inv_20000 : Real.exp (-10) < 1 / 20000 := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 10
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h2 : (73890 / 10000 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ he (by norm_num) (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have h4 : (5459 / 100 : ℝ) < Real.exp 4 := by
    have hp := pow_lt_pow_left₀ h2 (by norm_num) (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have h5 : (148 : ℝ) < Real.exp 5 := by
    have hm := mul_lt_mul'' h4 he (by norm_num) (by norm_num)
    rw [← Real.exp_add] at hm; norm_num at hm; linarith
  have h10 : (20000 : ℝ) < Real.exp 10 := by
    have hp := pow_lt_pow_left₀ h5 (by norm_num) (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  rw [Real.exp_neg, one_div]
  exact inv_lt_inv₀ (Real.exp_pos 10) (by norm_num) |>.mpr h10

theorem exp_neg_twenty_gt : (206115300 / 100000000000000000 : ℝ) < Real.exp (-20) := by
  have he : Real.exp 1 < 2718281829 / 1000000000 := by
    have hbd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 13) (by norm_num)
    have hhi := (abs_sub_le_iff.mp hbd).1
    simp [Finset.sum_range_succ, Nat.factorial] at hhi
    linarith
  have h2 : Real.exp 2 < 73890562 / 10000000 := by
    have hp := pow_lt_pow_left₀ he (Real.exp_pos 1).le (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have h4 : Real.exp 4 < 54598152 / 1000000 := by
    have hp := pow_lt_pow_left₀ h2 (Real.exp_pos 2).le (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have h5 : Real.exp 5 < 148413165 / 1000000 := by
    have hm := mul_lt_mul'' h4 he (Real.exp_pos 4).le (Real.exp_pos 1).le
    rw [← Real.exp_add] at hm; norm_num at hm; linarith
  have h10 : Real.exp 10 < 220264680 / 10000 := by
    have hp := pow_lt_pow_left₀ h5 (Real.exp_pos 5).le (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have h20 : Real.exp 20 < 485165300 := by
    have hp := pow_lt_pow_left₀ h10 (Real.exp_pos 10).le (show 2 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hinv : (1 / 485165300 : ℝ) < Real.exp (-20) := by
    rw [Real.exp_neg, one_div]
    exact inv_lt_inv₀ (by norm_num) (Real.exp_pos 20) |>.mpr h20
  have hnum2 : (206115300 / 100000000000000000 : ℝ) < 1 / 485165300 := by norm_num
  linarith

/-- Strict overlap of the analytic tail `(0, exp(-20)]` with the certified finite cell partitions
`[d_*, π]` for all four cases `m = 5, 6, 7, 8` (Table `tab:contact-m5-8`). -/
theorem m5_to_8_overlap_exp_neg_twenty :
    (20401980 / 10000000000000000 : ℝ) + 2095 / 100000000000000 < Real.exp (-20) ∧
    (19811839 / 10000000000000000 : ℝ) + 7996 / 100000000000000 < Real.exp (-20) ∧
    (19184526 / 10000000000000000 : ℝ) + 1427 / 10000000000000 < Real.exp (-20) ∧
    (20133169 / 10000000000000000 : ℝ) + 4783 / 100000000000000 < Real.exp (-20) := by
  have h := exp_neg_twenty_gt
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Diagonal enclosure and quadratic exponential remainder -/

noncomputable def tailDStar : ℝ := 2432 / 19625

theorem tailDStar_eq :
    (13 / 50 : ℝ) * (28 / 5) / (4 * (157 / 50)) + 1 / 125 = tailDStar := by
  unfold tailDStar; norm_num

theorem exp_neg_quad_upper {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-x) - (1 - x + x ^ 2 / 2)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)))).continuousOn
    · intro x _
      exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).sub
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          (((hasDerivAt_pow 2 x).div_const 2)))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2))
          (-Real.exp (-x) - (-1 + x)) x := by
        have h1 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        have h2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)
        convert h1.sub h2 using 1
        ring
      rw [hderiv.deriv]
      have hge := Real.add_one_le_exp (-x)
      linarith
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hle := hanti h0 hu hu
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at hle
  linarith

/-- For `b > 0`, `d > 0`: `0 ≤ d - (1 - exp(-b d))/b ≤ b d² / 2`. -/
theorem hb_linear_gap_bounds {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    0 ≤ d - (1 - Real.exp (-(b * d))) / b ∧
    d - (1 - Real.exp (-(b * d))) / b ≤ b * d ^ 2 / 2 := by
  have h1 : 1 - b * d ≤ Real.exp (-(b * d)) := by
    have := Real.add_one_le_exp (-(b * d)); linarith
  have h2 : Real.exp (-(b * d)) ≤ 1 - b * d + (b * d) ^ 2 / 2 :=
    exp_neg_quad_upper (mul_pos hb hd).le
  constructor
  · have hmul : (1 - Real.exp (-(b * d))) / b ≤ d := by
      rw [div_le_iff₀ hb]; linarith
    linarith
  · have hmul : b * d - (1 - Real.exp (-(b * d))) ≤ (b * d) ^ 2 / 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hb.le
    have hrew1 : (b * d - (1 - Real.exp (-(b * d)))) / b = d - (1 - Real.exp (-(b * d))) / b := by
      field_simp; ring
    have hrew2 : ((b * d) ^ 2 / 2) / b = b * d ^ 2 / 2 := by
      field_simp; ring
    linarith

/-- Diagonal enclosure (`eq:tail-diag-enc`) of Theorem `thm:endpoint-tail-m5-8`. -/
theorem endpoint_tail_diag_enclosure {b d A Flin : ℝ}
    (hb0 : 0 < b) (hb_hi : b ≤ 2 / 5) (hd : 0 < d)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ 2 / 3)
    (hFlin : |Flin / d ^ 2 + 1 / 8| < tailDStar) :
    -(1 / 8 : ℝ) - tailDStar <
      (Flin + A * (d - (1 - Real.exp (-(b * d))) / b)) / d ^ 2 ∧
    (Flin + A * (d - (1 - Real.exp (-(b * d))) / b)) / d ^ 2 <
      1 / 120 + tailDStar := by
  obtain ⟨hgap0, hgap_hi⟩ := hb_linear_gap_bounds hb0 hd
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hrew : (Flin + A * (d - (1 - Real.exp (-(b * d))) / b)) / d ^ 2 =
      Flin / d ^ 2 + A * ((d - (1 - Real.exp (-(b * d))) / b) / d ^ 2) := by
    field_simp; ring
  rw [hrew]
  have hterm0 : 0 ≤ A * ((d - (1 - Real.exp (-(b * d))) / b) / d ^ 2) :=
    mul_nonneg hA0 (div_nonneg hgap0 hd2.le)
  have hterm_hi : A * ((d - (1 - Real.exp (-(b * d))) / b) / d ^ 2) ≤ 2 / 15 := by
    have hdiv : (d - (1 - Real.exp (-(b * d))) / b) / d ^ 2 ≤ b / 2 := by
      rw [div_le_iff₀ hd2]
      linarith
    have h1 : A * ((d - (1 - Real.exp (-(b * d))) / b) / d ^ 2) ≤ A * (b / 2) :=
      mul_le_mul_of_nonneg_left hdiv hA0
    have h2 : A * (b / 2) ≤ (2 / 3) * ((2 / 5) / 2) :=
      mul_le_mul hA_hi (by linarith) (by positivity) (by norm_num)
    linarith
  have hlo : -(1 / 8 : ℝ) - tailDStar < Flin / d ^ 2 := by
    have := (abs_lt.mp hFlin).1; linarith
  have hhi : Flin / d ^ 2 < -(1 / 8 : ℝ) + tailDStar := by
    have := (abs_lt.mp hFlin).2; linarith
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Vertical slope lower bound (`eq:tail-B-lower`) and vertical ODE closure -/

theorem endpoint_tail_B_lower_scalar :
    (32 / 25 : ℝ) <
      ((497 / 500 : ℝ) * ((1739 / 1250) * 14 - 17 / 20) - 23 / 10 - 1 / 10 - 1 / 1000) /
        (4 * Real.pi) := by
  have hpi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hpi_pos : 0 < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ hpi_pos]
  linarith

/-- Step 3 of Theorem `thm:endpoint-tail-m5-8`: integrating the vertical ODE from `t = d`
to `t_- ∈ [(37/50) d, (4/5) d]` and `t_+ ∈ [(119/100) d, (63/50) d]` yields the exact
rational margins `1071919/157000000 > 1/200` and `-(32587283/294375000) < -1/10`. -/
theorem endpoint_tail_vertical_ode_closure {b d t_lo t_hi H_d H_lo H_hi : ℝ}
    (_hb0 : 0 < b) (hb_hi : b ≤ 2 / 5)
    (hd0 : 0 < d) (hd_hi : d ≤ Real.exp (-20))
    (htlo_lo : (37 / 50) * d ≤ t_lo) (htlo_hi : t_lo ≤ (4 / 5) * d)
    (hthi_lo : (119 / 100) * d ≤ t_hi) (hthi_hi : t_hi ≤ (63 / 50) * d)
    (hdiag_lo : -(1 / 8 : ℝ) - tailDStar < H_d / d ^ 2)
    (hdiag_hi : H_d / d ^ 2 < 1 / 120 + tailDStar)
    (hode_lo : Real.exp (b * d) * H_d - Real.exp (b * t_lo) * H_lo ≤
      -(32 / 25 * d) * (d - t_lo) * Real.exp (b * t_lo))
    (hode_hi : Real.exp (b * t_hi) * H_hi - Real.exp (b * d) * H_d ≤
      -(32 / 25 * d) * (t_hi - d) * Real.exp (b * d)) :
    (1071919 / 157000000 : ℝ) < H_lo / d ^ 2 ∧
    (1 / 200 : ℝ) * d ^ 2 ≤ H_lo ∧
    H_hi / d ^ 2 < -(32587283 / 294375000 : ℝ) ∧
    H_hi ≤ -(1 / 10 : ℝ) * d ^ 2 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd0
  have hexp20_lt : Real.exp (-20) < 1 / 100000000 := by
    have h := exp_neg_ten_lt_inv_20000
    have hsq : Real.exp (-20) = Real.exp (-10) * Real.exp (-10) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    have hmul := mul_lt_mul'' h h (Real.exp_pos (-10)).le (Real.exp_pos (-10)).le
    linarith [show (1 / 20000 : ℝ) * (1 / 20000) < 1 / 100000000 by norm_num]
  have hd_small : d < 1 / 100000000 := lt_of_le_of_lt hd_hi hexp20_lt
  -- Exponential ratio bounds: exp(b(d - t_lo)) ≤ 1000001/1000000 and 999/1000 ≤ exp(-b(t_hi - d))
  have hratio_lo_le : Real.exp (b * (d - t_lo)) ≤ 1000001 / 1000000 := by
    have hdiff_le : d - t_lo ≤ d := by linarith [show (0 : ℝ) ≤ t_lo by linarith]
    have harg : b * (d - t_lo) ≤ 1 / 10000000 := by
      have h1 : b * (d - t_lo) ≤ (2 / 5) * d := mul_le_mul hb_hi hdiff_le (by linarith) (by norm_num)
      linarith
    have h1 : Real.exp (b * (d - t_lo)) ≤ Real.exp (1 / 10000000) := Real.exp_le_exp.mpr harg
    have hneg : (9999999 / 10000000 : ℝ) ≤ (Real.exp (1 / 10000000))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 10000000 : ℝ))
      rw [Real.exp_neg] at h
      linarith
    have hinv : Real.exp (1 / 10000000) ≤ (9999999 / 10000000 : ℝ)⁻¹ := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 9999999 / 10000000) hneg
      rwa [inv_inv] at h
    have hnum : (9999999 / 10000000 : ℝ)⁻¹ ≤ 1000001 / 1000000 := by norm_num
    linarith
  have hratio_hi_ge : (999 / 1000 : ℝ) ≤ Real.exp (-(b * (t_hi - d))) := by
    have hdiff_le : t_hi - d ≤ d := by linarith
    have harg : b * (t_hi - d) ≤ 1 / 10000000 := by
      have h1 : b * (t_hi - d) ≤ (2 / 5) * d := mul_le_mul hb_hi hdiff_le (by linarith) (by norm_num)
      linarith
    have h1 := Real.add_one_le_exp (-(b * (t_hi - d)))
    linarith
  -- Lower contact bound
  have hlo_div : (1071919 / 157000000 : ℝ) < H_lo / d ^ 2 := by
    have hexp_tlo : 0 < Real.exp (b * t_lo) := Real.exp_pos _
    have hstep1 : Real.exp (b * (d - t_lo)) * H_d + (32 / 25 * d) * (d - t_lo) ≤ H_lo := by
      have hrew : Real.exp (b * d) = Real.exp (b * (d - t_lo)) * Real.exp (b * t_lo) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew] at hode_lo
      have hfac : (Real.exp (b * (d - t_lo)) * H_d + (32 / 25 * d) * (d - t_lo) - H_lo) *
          Real.exp (b * t_lo) ≤ 0 := by linarith
      have hle0 := nonpos_of_mul_nonpos_left hfac hexp_tlo
      linarith
    have hHd_lo : (-(1 / 8 : ℝ) - tailDStar) * d ^ 2 < H_d := (lt_div_iff₀ hd2).mp hdiag_lo
    have hcoef_neg : (-(1 / 8 : ℝ) - tailDStar) < 0 := by unfold tailDStar; norm_num
    have hHd_mul : (-(1 / 8 : ℝ) - tailDStar) * d ^ 2 * (1000001 / 1000000) <
        Real.exp (b * (d - t_lo)) * H_d := by
      have h1 : Real.exp (b * (d - t_lo)) * ((-(1 / 8 : ℝ) - tailDStar) * d ^ 2) <
          Real.exp (b * (d - t_lo)) * H_d :=
        mul_lt_mul_of_pos_left hHd_lo (Real.exp_pos _)
      have hneg_prod : (-(1 / 8 : ℝ) - tailDStar) * d ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef_neg.le hd2.le
      have h2 : (1000001 / 1000000 : ℝ) * ((-(1 / 8 : ℝ) - tailDStar) * d ^ 2) ≤
          Real.exp (b * (d - t_lo)) * ((-(1 / 8 : ℝ) - tailDStar) * d ^ 2) :=
        mul_le_mul_of_nonpos_right hratio_lo_le hneg_prod
      linarith
    have hdt_lo : (1 / 5 : ℝ) * d ≤ d - t_lo := by linarith
    have hdt_mul : (32 / 25 * d) * ((1 / 5 : ℝ) * d) ≤ (32 / 25 * d) * (d - t_lo) :=
      mul_le_mul_of_nonneg_left hdt_lo (by positivity)
    have hlo_d2 : ((-(1 / 8 : ℝ) - tailDStar) * (1000001 / 1000000) + (1 / 5) * (32 / 25)) * d ^ 2 < H_lo := by
      have hrew : (32 / 25 * d) * ((1 / 5 : ℝ) * d) = (1 / 5 : ℝ) * (32 / 25) * d ^ 2 := by ring
      linarith
    rw [lt_div_iff₀ hd2]
    have hnum : (1071919 / 157000000 : ℝ) <
        (-(1 / 8 : ℝ) - tailDStar) * (1000001 / 1000000) + (1 / 5) * (32 / 25) := by
      unfold tailDStar; norm_num
    exact (mul_lt_mul_of_pos_right hnum hd2).trans hlo_d2
  -- Upper contact bound
  have hhi_div : H_hi / d ^ 2 < -(32587283 / 294375000 : ℝ) := by
    have hexp_thi : 0 < Real.exp (b * t_hi) := Real.exp_pos _
    have hstep1 : H_hi ≤ Real.exp (-(b * (t_hi - d))) * (H_d - (32 / 25 * d) * (t_hi - d)) := by
      have hrew : Real.exp (b * d) = Real.exp (-(b * (t_hi - d))) * Real.exp (b * t_hi) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew] at hode_hi
      have hfac : (H_hi - Real.exp (-(b * (t_hi - d))) * (H_d - (32 / 25 * d) * (t_hi - d))) *
          Real.exp (b * t_hi) ≤ 0 := by linarith
      have hle0 := nonpos_of_mul_nonpos_left hfac hexp_thi
      linarith
    have hHd_hi : H_d < (1 / 120 + tailDStar) * d ^ 2 := (div_lt_iff₀ hd2).mp hdiag_hi
    have hdt_hi : (19 / 100 : ℝ) * d ≤ t_hi - d := by linarith
    have hdt_mul : (32 / 25 * d) * ((19 / 100 : ℝ) * d) ≤ (32 / 25 * d) * (t_hi - d) :=
      mul_le_mul_of_nonneg_left hdt_hi (by positivity)
    have hinner : H_d - (32 / 25 * d) * (t_hi - d) <
        ((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) * d ^ 2 := by
      have hrew : (32 / 25 * d) * ((19 / 100 : ℝ) * d) = (19 / 100 : ℝ) * (32 / 25) * d ^ 2 := by ring
      linarith
    have hcoef_neg : (1 / 120 + tailDStar) - (19 / 100) * (32 / 25) < 0 := by
      unfold tailDStar; norm_num
    have hinner_neg : ((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) * d ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_neg.le hd2.le
    have h1 : Real.exp (-(b * (t_hi - d))) * (H_d - (32 / 25 * d) * (t_hi - d)) <
        Real.exp (-(b * (t_hi - d))) * (((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) * d ^ 2) :=
      mul_lt_mul_of_pos_left hinner (Real.exp_pos _)
    have h2 : Real.exp (-(b * (t_hi - d))) * (((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) * d ^ 2) ≤
        (999 / 1000 : ℝ) * (((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) * d ^ 2) :=
      mul_le_mul_of_nonpos_right hratio_hi_ge hinner_neg
    have hhi_d2 : H_hi < ((999 / 1000 : ℝ) * ((1 / 120 + tailDStar) - (19 / 100) * (32 / 25))) * d ^ 2 := by
      linarith
    rw [div_lt_iff₀ hd2]
    have hnum : (999 / 1000 : ℝ) * ((1 / 120 + tailDStar) - (19 / 100) * (32 / 25)) <
        -(32587283 / 294375000 : ℝ) := by
      unfold tailDStar; norm_num
    exact hhi_d2.trans (mul_lt_mul_of_pos_right hnum hd2)
  refine ⟨hlo_div, ?_, hhi_div, ?_⟩
  · have h1 : (1 / 200 : ℝ) < 1071919 / 157000000 := by norm_num
    have := (lt_div_iff₀ hd2).mp (h1.trans hlo_div)
    linarith
  · have h1 : -(32587283 / 294375000 : ℝ) < -(1 / 10 : ℝ) := by norm_num
    have := (div_lt_iff₀ hd2).mp (hhi_div.trans h1)
    linarith

/-! ### 4. Global height, flux, and angular-velocity closure for `m ∈ {5, 6, 7, 8}` -/

theorem m5_to_8_global_flux_and_omega {m : ℕ} (hm_lo : 5 ≤ m) (_hm_hi : m ≤ 8)
    {uMax A : ℝ} (hu_le : uMax ≤ 8 / 5) (hA_pos : 0 < A) (hA_le : A ≤ 2 / 3) :
    (2 / (m : ℝ)) * uMax ≤ 16 / 25 ∧
    (2 / (m : ℝ)) * uMax < Real.log 2 ∧
    0 < A ∧ A < (m : ℝ) / 4 ∧
    (1 / 4 : ℝ) < 1 / 2 - A / (m : ℝ) ∧ 1 / 2 - A / (m : ℝ) < 1 / 2 := by
  have hmR_lo : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hbu : (2 / (m : ℝ)) * uMax ≤ 16 / 25 := by
    have h1 : (2 / (m : ℝ)) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 5)]; linarith
    by_cases hu0 : 0 ≤ uMax
    · exact (mul_le_mul h1 hu_le hu0 (by norm_num)).trans (by norm_num)
    · push_neg at hu0
      have : (2 / (m : ℝ)) * uMax ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu0.le
      linarith
  have hlog : (16 / 25 : ℝ) < Real.log 2 := lt_trans (by norm_num) two_thirds_lt_log_two
  have hA_lt : A < (m : ℝ) / 4 := by linarith
  have hdiv_pos : 0 < A / (m : ℝ) := div_pos hA_pos hmPos
  have hdiv_lt : A / (m : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 4)]; linarith
  exact ⟨hbu, hbu.trans_lt hlog, hA_pos, hA_lt, by linarith, by linarith⟩

#print axioms exp_neg_ten_lt_inv_20000
#print axioms exp_neg_twenty_gt
#print axioms m5_to_8_overlap_exp_neg_twenty
#print axioms endpoint_tail_diag_enclosure
#print axioms endpoint_tail_B_lower_scalar
#print axioms endpoint_tail_vertical_ode_closure
#print axioms m5_to_8_global_flux_and_omega
end VortexM2
