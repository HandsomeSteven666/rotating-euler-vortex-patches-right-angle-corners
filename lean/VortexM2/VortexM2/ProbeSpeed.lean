import VortexM2.ProbeNumbers

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem fast_aux (hm : 7 ≤ m) (hc4 : tollValue (1/4) < rectJb (2/m) 4)
    (hcR : tollValue (1/16) < rectJb (2/m) roof) (w : Cone L U roof κ) (hg : G ∈ strip L U)
    (hs : 0 ≤ H m G Real.pi (G Real.pi)) : 1/4 < speed m G := by
  have hm1 : 1 ≤ m := by omega
  have hm9 : (7:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let b := 2/(m:ℝ)
  have hb : 0 < b := by unfold b; positivity
  let t := G Real.pi
  have ht : t ≤ roof := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  have hf : flux m G ≤ height m t :=
    (flux_bounds hm1 (Monotone.measurable hg.2)
      (fun s h1 h2 => (interior_height w hg ⟨h1,h2⟩).1)
      (M := t) (fun _ h => hg.2 h.2)).2
  by_contra! hbad
  change speed m G ≤ 1/4 at hbad
  have hA : 1/(2*b) ≤ flux m G := by
    have hh : 1/4 ≤ flux m G / m := by unfold speed at hbad; linarith
    rw [le_div_iff₀ hm0] at hh
    rwa [show 1/(2*b) = (1:ℝ)/4*m by unfold b; rw [← mul_div_assoc, div_div_eq_mul_div]; ring]
  have ht0 : 1/(2*b) ≤ (1 - Real.exp (-b*t))/b := hA.trans hf
  have hexp : Real.exp (-b*t) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) hb] at ht0
    apply le_of_mul_le_mul_right _ hb
    linarith only [ht0]
  have hlog : -b*t ≤ Real.log (1/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  rw [one_div,Real.log_inv] at hlog
  have ht3 : 12/5 ≤ t := by
    have hu : 12/5*b ≤ 24/35 := by
      unfold b
      rw [← mul_div_assoc,div_le_iff₀ hm0]
      linarith
    apply le_of_mul_le_mul_left _ hb
    linarith only [hu,hlog,Real.log_two_gt_d9]
  have ht1 : 1/(2*b) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_two_gt_d9]
  have hbudget : ∃ c, CostOK t c ∧ tollValue c < rectJb b t := by
    rcases le_total t 4 with h|h
    · exact ⟨_,fee1 ht3,hc4.trans_le (rectJb_antitone hb ht1 h)⟩
    exact ⟨_,fee2 h,hcR.trans_le (rectJb_antitone hb ht1 ht)⟩
  obtain ⟨c,hc,hJ⟩ := hbudget
  rw [rectJb_eq_sub hb.ne'] at hJ
  change tollValue c < height m t / (2*b) - rectPotential b t at hJ
  have hh : 0 ≤ height m t := (show 0 ≤ 1/(2*b) by positivity).trans (hA.trans hf)
  have hz : height m t * flux m G ≤ potential m G Real.pi t := sub_nonneg.mp hs
  have hu : potential m G Real.pi t ≤ rectPotential b t + tollValue c := top_potential hm1 w hg hc
  have hp := mul_le_mul_of_nonneg_left hA hh
  rw [← mul_div_assoc,mul_one] at hp
  exact hJ.not_le (sub_le_iff_le_add'.mpr (hp.trans (hz.trans hu)))

theorem fast (w : Cone L U roof κ) (hg : G ∈ strip L U)
    (hs : 0 ≤ H 7 G Real.pi (G Real.pi)) : 1/4 < speed 7 G :=
  fast_aux (by decide) m4 mR w hg hs

#print axioms fast

end
end VortexM2.Probe
