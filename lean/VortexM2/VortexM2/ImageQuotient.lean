import VortexM2.ImageColumn
open Set MeasureTheory
namespace VortexM2.Reflected
open Sector
noncomputable section
variable {b a x t u : ℝ}

theorem numerator (hb : b ∈ Ico (-1:ℝ) 1) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x*ds b a x-col b a x ≤ 0 := by
  have hb2 : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
  have hp : 0 < D b (x+a)*D b (x-a) := mul_pos (pos hb.2 _) (pos hb.2 _)
  rcases le_total 0 (discr b a x) with h|h
  · have hh : D b (x+a)*D b (x-a) ≤ D b x ^ 2 := by
      apply sub_nonpos.mp
      rw [prod]
      unfold discr at h
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_cosh _))
        (by linarith [Real.one_le_cosh a])
    have he := Real.log_le_log hp hh
    rw [Real.log_mul (pos hb.2 _).ne' (pos hb.2 _).ne',Real.log_pow] at he
    push_cast at he
    have hd : ds b a x ≤ 0 := sub_nonpos.mpr he
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx hd).trans (col_pos hb.2 ha hx))
  let f (v : ℝ) := v*ds b a v-col b a v
  have hd (v : ℝ) : HasDerivAt f (v*(R b (v+a)+R b (v-a)-2*R b v)) v := by
    convert ((hasDerivAt_id' v).mul (second hb.2 a v)).sub (dcol hb.2 a v) using 1
    ring
  have hm : AntitoneOn f (Icc 0 x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
    intro v hv
    have hv' : v ∈ Icc 0 x := interior_subset hv
    have hq : discr b a v ≤ 0 := by
      unfold discr at h ⊢
      rcases le_total b 0 with hb'|hb'
      · linarith [mul_nonpos_of_nonpos_of_nonneg hb' (by positivity : 0 ≤ Real.cosh v),Real.one_le_cosh a]
      have hc : Real.cosh v ≤ Real.cosh x :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hv'.1,abs_of_nonneg hx]; exact hv'.2)
      linarith [mul_le_mul_of_nonneg_left hc hb']
    rw [fact hb.2]
    exact mul_nonpos_of_nonneg_of_nonpos hv'.1 (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [Real.one_le_cosh a])
      (Real.sinh_nonneg_iff.mpr hv'.1)) hq)
      (mul_pos (mul_pos (pos hb.2 _) (pos hb.2 _)) (pos hb.2 _)).le)
  exact (hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx).trans
    (by unfold f; linarith [col_pos hb.2 ha (le_refl (0:ℝ))])

theorem decreasing (hb : b ∈ Ico (-1:ℝ) 1) (ha : 0 ≤ a) :
    AntitoneOn (fun x => col b a x / x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := (dcol hb.2 a x).div (hasDerivAt_id' x) hx.ne'
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx0 : 0 < x := interior_subset hx
  simp only [mul_one,mul_comm (ds b a x) x]
  exact div_nonpos_of_nonpos_of_nonneg (numerator hb ha hx0.le) (sq_nonneg _)

theorem reweight {f : ℝ → ℝ} (m : ℕ) (ha : 0 ≤ a) (hf : Continuous f)
    (h : ∀ s ∈ Icc 0 a, (∫ y in (0:ℝ)..s, f y) ≤ 0) :
    (∫ y in (0:ℝ)..a, weight m y*f y) ≤ 0 := by
  let F (s : ℝ) := ∫ y in (0:ℝ)..s, f y
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hw := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := a)
    (fun x _ => dw m x) (fun x _ => hd x)
    ((continuous_const.mul (weight_cont m)).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hn : 0 ≤ ∫ y in (0:ℝ)..a, (-(2/(m:ℝ))*weight m y)*F y := by
    apply intervalIntegral.integral_nonneg ha
    exact fun x hx => mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (Real.exp_pos _).le) (h x hx)
  rw [hw,show F 0 = 0 by simp [F],mul_zero,sub_zero]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (h a ⟨ha,le_rfl⟩)).trans hn)

theorem weighted (m : ℕ) (hb : b ∈ Ico (-1:ℝ) 1) (ha : 0 ≤ a)
    (ht : 0 < t) (htu : t ≤ u) :
    (∫ y in (0:ℝ)..a, weight m y * delta b u y)/u ≤
    (∫ y in (0:ℝ)..a, weight m y * delta b t y)/t := by
  let f (y : ℝ) := delta b u y / u - delta b t y / t
  have hu := continuous_delta hb.2 u
  have hv := continuous_delta hb.2 t
  have h := reweight (f := f) m ha ((hu.div_const _).sub (hv.div_const _)) (by
    intro s hs
    unfold f
    rw [intervalIntegral.integral_sub ((hu.div_const _).intervalIntegrable _ _)
      ((hv.div_const _).intervalIntegrable _ _),intervalIntegral.integral_div,
      intervalIntegral.integral_div,sub_nonpos]
    exact decreasing hb hs.1 ht (ht.trans_le htu) htu)
  simp only [f,mul_sub,← mul_div_assoc] at h
  rw [intervalIntegral.integral_sub (((weight_cont m).mul hu).div_const u |>.intervalIntegrable _ _)
    (((weight_cont m).mul hv).div_const t |>.intervalIntegrable _ _),intervalIntegral.integral_div,
    intervalIntegral.integral_div,sub_nonpos] at h
  exact h

#print axioms weighted
end
end VortexM2.Reflected
