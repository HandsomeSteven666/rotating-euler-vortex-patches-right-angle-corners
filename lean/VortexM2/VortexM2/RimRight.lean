import VortexM2.RimLeft

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem grow (hx : 2/5 ≤ x) : Real.cosh x ≤ 2/5*Real.cosh (x+4/3) := by
  have hy : Real.cosh x ≤ 3*Real.sinh x := by
    have hh : 2 ≤ Real.exp (2*x) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith [Real.log_two_lt_d9])
    rw [show 2*x = x-(-x) by ring,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hh
    rw [Real.cosh_eq,Real.sinh_eq]
    linarith only [hh]
  have hs : 3/2 ≤ Real.sinh (4/3) := by
    linarith only [(cosh_bounds (by norm_num) exp4).2.1]
  rw [Real.cosh_add]
  linarith only [hy,mul_le_mul_of_nonneg_left (farther (le_refl (4/3:ℝ))) (Real.cosh_pos x).le,
    mul_le_mul_of_nonneg_left hs (Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ x))]

theorem point_right (ha : Edge a) (hb : Edge b) (hy : RegularY y) (hl : y < low)
    (hs : s ∈ Icc (Real.pi/2) Real.pi) : Q a b y s ≤ 0 := by
  have hx : Real.cos s ≤ 0 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hs.2 hs.1).trans_eq
      Real.cos_pi_div_two
  have hw := cosh3 (show |low-y| ≤ low by rw [abs_of_pos (sub_pos.mpr hl)];linarith [hy.1])
  have hv := grow (show 2/5 ≤ high-y by unfold low at hl; unfold high; linarith)
  rw [show high-y+4/3 = roof-y by unfold high roof;ring] at hv
  have hu : 0 < 2/5*(Real.cosh (roof-y)+Real.cos s) := mul_pos (by norm_num) (at_top hy s)
  have hp : logs a (low-y) s ≤ Real.log (31/25) := by
    apply paired (sub_ne_zero.mpr hy.2.2.1) (by norm_num)
    exact (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hx
      ((cos_edge ha).trans (by norm_num)))).trans hw
  have hq : logs b (high-y) s ≤ Real.log (2/5*(Real.cosh (roof-y)+Real.cos s)) := by
    apply paired (sub_ne_zero.mpr hy.2.2.2) hu
    linarith only [hv,mul_le_mul_of_nonpos_left ((cos_edge hb).trans (by norm_num :
      -(99/100:ℝ) ≤ -(2/5))) hx]
  rw [Real.log_mul (by norm_num) (at_top hy s).ne'] at hq
  have hc : 2/3 + Real.log (31/25) + Real.log (2/5) ≤ 0 := by
    rw [← Real.exp_le_exp,Real.exp_zero,Real.exp_add,Real.exp_add,
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    linarith only [exp3.2]
  have hN : 0 ≤ Real.log (kernelN s y) :=
    Real.log_nonneg ((Real.one_le_cosh y).trans ((le_sub_self_iff _).mpr hx))
  unfold Q
  linarith only [hp,hq,hc,hN]

theorem bottom (ha : Edge a) (hb : Edge b) (hy : RegularY y) (hl : y < low)
    (hr : r ∈ Icc 0 Real.pi) : Fourth.balance a b y r ≤ 0 := by
  rcases le_total r (Real.pi/2) with h|h
  · have i := (ct a b hy).intervalIntegrable (μ := volume)
    have he := intervalIntegral.integral_add_adjacent_intervals (i 0 r) (i r Real.pi)
    rw [formula _ _ _ hy,total a b hy hl] at he
    linarith only [he,initial ha hb hy hl ⟨hr.1,h⟩,mul_pos Real.pi_pos hy.1]
  simpa using suffix_bound a b (r := r) (c := 0) hy hr.2
    (fun _ hs => point_right ha hb hy hl ⟨h.trans hs.1,hs.2⟩)

end
end VortexM2.Rim
