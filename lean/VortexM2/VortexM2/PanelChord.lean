import VortexM2.PanelNode

open Set MeasureTheory
namespace VortexM2.Panels
open Sector Barrier
noncomputable section
variable {m : ℕ} {M A x y u v : ℝ}
variable {p q : Node}

def chord (m : ℕ) (x u k t : ℝ) := weight m t*(u+(t-x)*k)
def prim (m : ℕ) (x u k t : ℝ) :=
  -(weight m t*((u+(t-x)*k)/(2/m)+k/(2/m)^2))

theorem area (hm : 1 ≤ m) (x y u k : ℝ) :
    (∫ t in x..y, chord m x u k t) = prim m x u k y - prim m x u k x := by
  have h : Continuous (chord m x u k) := (weight_cont m).mul
    (continuous_const.add ((continuous_id'.sub continuous_const).mul continuous_const))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (h.intervalIntegrable _ _)
  intro t _
  have hb := Vertical.rate_pos hm
  have ha := ((((hasDerivAt_id' t).sub_const x).mul_const k).const_add u).div_const (2/(m:ℝ))
  convert ((dw m t).mul (ha.add_const (k/(2/(m:ℝ))^2))).neg using 1
  unfold chord
  generalize 2/(m:ℝ) = b at *
  field_simp
  ring

theorem chord_le (hA : 0 ≤ A) (hx : x ∈ Ico 0 M) (hy : y ∈ Ico 0 M) (hxy : x < y)
    (hu : B A M x ≤ u) (hv : B A M y ≤ v) {t : ℝ} (ht : t ∈ Icc x y) :
    B A M t ≤ u+(t-x)*((v-u)/(y-x)) := by
  have hd := sub_pos.mpr hxy
  have hl := div_nonneg (sub_nonneg.mpr ht.2) hd.le
  have hr := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have h1 : (y-t)/(y-x)+(t-x)/(y-x) = 1 := by field_simp
  have he := (Barrier.convex hA M).2 hx hy hl hr h1
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (y-t)/(y-x)*x + (t-x)/(y-x)*y = t by field_simp; ring] at he
  refine (he.trans (add_le_add (mul_le_mul_of_nonneg_left hu hl)
    (mul_le_mul_of_nonneg_left hv hr))).trans_eq ?_
  field_simp
  ring

theorem w_ok {a : ℚ} (h : checkW m a = true) :
    (1:ℝ)/hi (arg m a) ≤ weight m a ∧ weight m a ≤ (1:ℝ)/lo (arg m a) := by
  simp only [checkW,decide_eq_true_eq] at h
  have he := sound h.1 h.2.1
  have hp : 0 < (lo (arg m a):ℝ) := by exact_mod_cast h.2.2
  rw [weight,neg_mul,Real.exp_neg,show 2/(m:ℝ)*(a:ℝ) = (arg m a:ℝ) by unfold arg; push_cast; rfl]
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) he.2,one_div_le_one_div_of_le hp he.1⟩

theorem a_ok {a r : ℚ} (hm : 1 ≤ m) (h : checkA m r a = true) :
    0 ≤ a ∧ (a:ℝ) ≤ height m r := by
  simp only [checkA,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.2.1,le_trans (Rat.cast_le (K := ℝ) |>.mpr h.2.2) ?_⟩
  unfold height
  push_cast
  exact div_le_div_of_nonneg_right (sub_le_sub_left (w_ok h.1).2 _) (Vertical.rate_pos hm).le

theorem scale_ok {a : ℚ} (h : checkW m a = true) (c : ℚ) :
    weight m a * (c:ℝ) ≤ (scale m a c:ℝ) := by
  have he := w_ok h
  unfold scale
  push_cast
  rcases le_total 0 (c:ℝ) with hc|hc
  · refine le_trans ?_ (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right he.2 hc).trans_eq (by ring)
  refine le_trans ?_ (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right he.1 hc).trans_eq (by ring)

theorem up_le (a : ℚ) : (a:ℝ) ≤ (up a:ℝ) := by
  apply Rat.cast_le.mpr
  unfold up
  exact (le_div_iff₀ (by norm_num : (0:ℚ)<10^7)).mpr (Int.le_ceil _)

theorem panel (hm : 1 ≤ m) (h : p.x < q.x)
    (hp : checkW m p.x = true) (hq : checkW m q.x = true) :
    (∫ t in (p.x:ℝ)..q.x, chord m p.x p.c (rise p q) t) ≤ (up (price m p q) : ℝ) := by
  refine le_trans ?_ (up_le _)
  have he : (p.c:ℝ) + ((q.x:ℝ)-p.x)*(rise p q:ℝ) = q.c := by
    have hd : (q.x:ℝ) - p.x ≠ 0 := (sub_pos.mpr (by exact_mod_cast h)).ne'
    unfold rise
    push_cast
    field_simp
  rw [area hm,prim,prim,he,sub_self,zero_mul,add_zero,price,Rat.cast_add]
  apply le_trans _ (add_le_add (scale_ok hp _) (scale_ok hq _))
  push_cast
  exact le_of_eq (by ring)
#print axioms panel

end
end VortexM2.Panels
