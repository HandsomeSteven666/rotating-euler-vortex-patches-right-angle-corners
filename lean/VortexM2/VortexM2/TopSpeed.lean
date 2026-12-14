import VortexM2.TopPotential
import VortexM2.BandClosure

/-! Strict speed bound at every symmetry above four. Only the middle
three caps need the comparison at the top of an actual solution. -/
open Set
namespace VortexM2.Band
open Sector
noncomputable section

def capFor (m : ℕ) : ℝ :=
  if m ≤ 8 then 8/5 else if m = 9 then 51/10 else if m = 10 then 9/2
  else if m = 11 then 21/5 else 4

variable {m : ℕ} {G L U : ℝ → ℝ} {M κ : ℝ}

theorem margin (hm : 9 ≤ m) (hm' : m ≤ 11) : 7/16 < rectJb (2/m) (capFor m) := by
  have hm1 : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < 2/(m:ℝ) := div_pos (by norm_num) (by linarith)
  let r := rectH0 (2/m)
  have hr : 0 < r := div_pos (by linarith [two_thirds_lt_log_two]) hb
  have hd : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  have hc : 0 ≤ rectCutoff r :=
    Real.log_nonneg ((one_le_div hd).mpr (by linarith [Real.exp_pos (-r)]))
  have hl : 0 ≤ Real.log ((1 + Real.exp (-r))/(1 - Real.exp (-r))) :=
    Real.log_nonneg ((one_le_div hd).mpr (by linarith [Real.exp_pos (-r)]))
  have he : 7/16 ≤ rectDeficit r + 1/20 := by
    unfold rectDeficit
    nlinarith [Real.pi_gt_d2,mul_nonneg (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2)) hl]
  apply he.trans_lt
  unfold r
  obtain ⟨h9,h10,h11⟩ := m9_m10_m11_rect_comp_certified
  interval_cases m
  · simpa [capFor] using h9.2.2
  · simpa [capFor] using h10.2.2
  · simpa [capFor] using h11.2.2

theorem top_speed (hm : 9 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (hc : 7/16 < rectJb (2/m) M) : 1/4 < speed m G := by
  have hm1 : 1 ≤ m := by omega
  have hm9 : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let b := 2/(m:ℝ)
  have hb : 0 < b := by unfold b; positivity
  let t := G Real.pi
  have ht : t ≤ M := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  have hf : flux m G ≤ height m t :=
    (flux_bounds hm1 (Monotone.measurable hg.2)
      (fun s h1 h2 => (interior_height w hg ⟨h1,h2⟩).1)
      (M := t) (fun _ h => hg.2 h.2)).2
  by_contra! hbad
  have hA : 1/(2*b) ≤ flux m G := by
    have hh : 1/4 ≤ flux m G / m := by unfold speed at hbad; linarith
    rw [le_div_iff₀ hm0] at hh
    rwa [show 1/(2*b) = (1:ℝ)/4*m by unfold b; rw [← mul_div_assoc, div_div_eq_mul_div]; ring]
  have ht0 : 1/(2*b) ≤ (1 - Real.exp (-b*t))/b := hA.trans hf
  have hexp : Real.exp (-b*t) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) hb] at ht0
    nlinarith
  have hlog : -b*t ≤ Real.log (1/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  rw [one_div,Real.log_inv] at hlog
  have ht3 : 3 ≤ t := by
    have hu : 3*b ≤ 2/3 := by
      unfold b
      rw [← mul_div_assoc,div_le_iff₀ hm0]
      linarith
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt hb,two_thirds_lt_log_two]
  have ht1 : 1/(2*b) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    linarith [two_thirds_lt_log_two]
  have hJ := hc.trans_le (rectJb_antitone hb ht1 ht)
  rw [rectJb_eq_sub hb.ne'] at hJ
  change 7/16 < height m t / (2*b) - rectPotential b t at hJ
  have hh : 0 ≤ height m t := (show 0 ≤ 1/(2*b) by positivity).trans (hA.trans hf)
  have hz : potential m G Real.pi t = height m t * flux m G :=
    sub_eq_zero.mp (hs _ ⟨Real.pi_pos,le_rfl⟩)
  have hu : potential m G Real.pi t ≤ rectPotential b t + 7/16 := top_bound hm1 w hg ht3
  have hp := mul_le_mul_of_nonneg_left hA hh
  rw [← mul_div_assoc,mul_one] at hp
  linarith

theorem small_speed (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hM : (2/(m:ℝ))*M < Real.log 2) : 1/4 < speed m G := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hw : 1/2 < weight m M := by
    rw [weight,neg_mul,Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr
      ((Real.lt_log_iff_exp_lt (by norm_num)).mp hM)
  have h : flux m G ≤ height m M := (flux_bounds hm (Monotone.measurable hg.2)
    (fun s h1 h2 => (interior_height w hg ⟨h1,h2⟩).1)
    (fun s hx => (w.cap hg s hx).2.1)).2
  have hu : flux m G < (m:ℝ)/4 := by
    refine h.trans_lt ?_
    rw [height,div_lt_iff₀ (by positivity),show (m:ℝ)/4*(2/m) = 1/2 by field_simp; ring]
    linarith
  have hd : flux m G / m < 1/4 := (div_lt_iff₀ hm0).mpr (by linarith)
  unfold speed
  linarith

theorem before_regularity (hm : 5 ≤ m) (w : Cone L U (capFor m) κ)
    (hg : G ∈ strip L U) (hs : Solves m G) : 1/4 < speed m G := by
  have hq := small_speed (by omega : 1 ≤ m) w hg
  by_cases h8 : m ≤ 8
  · apply hq
    simp only [capFor,if_pos h8]
    have hm5 : (5:ℝ) ≤ m := by exact_mod_cast hm
    apply lt_of_le_of_lt _ two_thirds_lt_log_two
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (m:ℝ))]
    linarith
  by_cases h12 : 12 ≤ m
  · apply hq
    rw [show capFor m = 4 by unfold capFor; split_ifs <;> first | rfl | omega]
    exact (m12_up_bM_lt_log_two h12).2
  exact top_speed (by omega) w hg hs (margin (by omega) (by omega))

theorem strong (hm : 5 ≤ m) (e : Inputs m L U (capFor m) κ) :
    ∃ G, CertifiedMfoldRightAnglePatch m G (speed m G) ∧ 1/4 < speed m G := by
  obtain ⟨G,hg,hs,_⟩ := solve (by omega : 1 ≤ m) e.cone e.contact
  have hq := before_regularity hm e.cone hg hs
  refine ⟨_,realize (by omega : 2 ≤ m) e hg hs hq,?_⟩
  rw [speed,flux_eq]
  exact hq

#print axioms top_speed
#print axioms strong
end
end VortexM2.Band
