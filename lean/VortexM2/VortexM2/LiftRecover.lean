import VortexM2.LiftEnd

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


variable {ts : List ℝ}

/-- At every coordinate the original update can only move down. -/
theorem base (hf : raiseAt m M L U ts G = G) (d : ℝ) :
    update m M L U G d ≤ G d :=
  (base_le m M L U G ts d).trans_eq (congrFun hf d)

theorem subcap (hg : G ∈ strip L U)
    (hf : raiseAt m M L U ts G = G)
    (hd : d ∈ Ioc 0 Real.pi) (hu : G d = U d → G d < M → H m G d (G d) < 0)
    (ht : G d < M) : H m G d (G d) ≤ 0 := by
  by_contra! h
  have hh := base hf d
  have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
  simp only [update,clipped,hx,if_neg hd.1.ne',step,scaled] at hh
  have hU := lt_of_le_of_ne (hg.1.2 d) (fun he => (hu he ht).not_le h.le)
  have hpos := div_pos (mul_pos (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
  exact (lt_min hU (lt_max_of_lt_right
    (lt_max_of_lt_right (lt_add_of_pos_right _ hpos)))).not_le hh

theorem recover (hm : 1 ≤ m) (e : Cone L U M κ) (hg : G ∈ strip L U)
    (hf : raiseAt m M L U ts G = G) (hv : d < Real.pi → Trans m G)
    (hd : d ∈ Ioc 0 Real.pi) (hl : G d = L d → 0 < H m G d (G d)) :
    0 ≤ H m G d (G d) := by
  by_contra! h
  have hp := (interior_height e hg hd).1
  have hw : update m M L U G d < G d := by
    have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
    simp only [update,clipped,hx,if_neg hd.1.ne',step,scaled]
    have hL := lt_of_le_of_ne (hg.1.1 d) (fun he => h.not_le (hl he.symm).le)
    have hn := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
    exact lt_of_le_of_lt (min_le_right _ _) (max_lt hL (max_lt hp (add_lt_of_neg_right _ hn)))
  obtain ⟨t,ht,htd,htu,hs⟩ := from_trial hd hp (congrFun hf d).ge hw
  have hlt := lt_of_le_of_ne htd (fun he => h.not_le (he.symm ▸ hs))
  have hc := level_cut e hg hf hd ht (hp.trans hlt) htd htu hs
  rcases hd.2.eq_or_lt with rfl|hd'
  · exact (end_neg hm e hg hlt h).not_le hs
  have hb := hc.2 _ ⟨Real.pi_pos,le_rfl⟩ hd'
  exact no_cross hm e hg (hv hd') hd hp hb hlt (at_cut hg.2 d) hc h.le hs

end
end VortexM2.Lift
