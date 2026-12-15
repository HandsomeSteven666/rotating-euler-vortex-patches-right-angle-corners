import VortexM2.FiveNumbers

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem fast (w : Cone L U roof κ) (hg : G ∈ strip L U)
    (hs : 0 ≤ H (5:ℕ) G Real.pi (G Real.pi)) : 1/4 < speed (5:ℕ) G := by
  have hm1 : 1 ≤ (5:ℕ) := by decide
  let b := 2/((5:ℕ):ℝ)
  have hb : 0 < b := by unfold b; positivity
  let t := G Real.pi
  have ht : t ≤ roof := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  have hf : flux (5:ℕ) G ≤ height (5:ℕ) t :=
    (flux_bounds hm1 (Monotone.measurable hg.2)
      (fun s h1 h2 => (interior_height w hg ⟨h1,h2⟩).1)
      (M := t) (fun _ h => hg.2 h.2)).2
  by_contra! hbad
  change speed (5:ℕ) G ≤ 1/4 at hbad
  have hA : 1/(2*b) ≤ flux 5 G := by
    norm_num [speed,b] at hbad ⊢
    linarith
  have ht0 : 1/(2*b) ≤ (1 - Real.exp (-b*t))/b := hA.trans hf
  have hexp : Real.exp (-b*t) ≤ 1/2 := by
    norm_num [b] at ht0 ⊢
    linarith only [ht0]
  have hlog : -b*t ≤ Real.log (1/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  rw [one_div,Real.log_inv] at hlog
  have ht3 : 5/3 ≤ t := by
    norm_num [b] at hlog
    linarith only [hlog,Real.log_two_gt_d9]
  have ht1 : 1/(2*b) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_two_gt_d9]
  have hbudget : ∃ c, potential 5 G Real.pi t ≤ rectPotential b t + c ∧ c < rectJb b t := by
    rcases le_total t (23/10) with h|h
    · exact ⟨_,Six.top_potential hm1 w hg (feeA ht3),mA.trans_le (rectJb_antitone hb ht1 h)⟩
    rcases le_total t gate with r|r
    · exact ⟨_,Six.top_potential hm1 w hg (feeB h),mB.trans_le (rectJb_antitone hb ht1 r)⟩
    exact ⟨_,top_potential w hg r,mR.trans_le (rectJb_antitone hb ht1 ht)⟩
  obtain ⟨c,hu,hJ⟩ := hbudget
  rw [rectJb_eq_sub hb.ne'] at hJ
  change c < height 5 t / (2*b) - rectPotential b t at hJ
  have hh : 0 ≤ height 5 t := (show 0 ≤ 1/(2*b) by positivity).trans (hA.trans hf)
  have hz : height 5 t * flux 5 G ≤ potential 5 G Real.pi t := sub_nonneg.mp hs
  have hp := mul_le_mul_of_nonneg_left hA hh
  rw [← mul_div_assoc,mul_one] at hp
  exact hJ.not_le (sub_le_iff_le_add'.mpr (hp.trans (hz.trans hu)))

#print axioms fast

end
end VortexM2.Five
