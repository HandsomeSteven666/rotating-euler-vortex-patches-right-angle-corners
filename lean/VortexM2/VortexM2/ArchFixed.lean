import VortexM2.ArchSides

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

/-- A fixed point can fail the equation only on the flat portion of the upper wall. -/
theorem alternative (hm : 1 ≤ m) (hM : M ∈ Icc 1 6) (hbM : 2/(m:ℝ)*M ≤ 6/5)
    (hg : G ∈ strip lo (hi M)) (hf : update m M lo (hi M) G = G)
    (hd : d ∈ Ioc 0 Real.pi) :
    H m G d (G d) = 0 ∨ (G d = M ∧ 0 < H m G d (G d)) := by
  have w := cone hM
  have hc := sides hm hM hbM hg hd
  have hp := (interior_height w hg hd).1
  have he := congrFun hf d
  have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
  simp only [update,clipped,hx,if_neg hd.1.ne',step,scaled] at he
  rcases lt_trichotomy (H m G d (G d)) 0 with h|h|h
  · have hl := lt_of_le_of_ne (hg.1.1 d) (fun hh => not_le.mpr (hc.1 hh.symm) h.le)
    have hneg := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
    exact False.elim ((ne_of_lt (lt_of_le_of_lt (min_le_right _ _)
      (max_lt hl (max_lt hp (add_lt_of_neg_right _ hneg))))) he)
  · exact .inl h
  · right
    refine ⟨?_,h⟩
    apply le_antisymm (w.cap hg d hd).2.1
    apply le_of_not_gt
    intro ht
    have hu := lt_of_le_of_ne (hg.1.2 d) (fun hh => not_le.mpr (hc.2 hh ht) h.le)
    have hpos := div_pos (mul_pos (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
    exact False.elim ((ne_of_gt (lt_min hu (lt_max_of_lt_right
      (lt_max_of_lt_right (lt_add_of_pos_right _ hpos))))) he)

abbrev mid := Real.pi/2

theorem mid_mem : mid ∈ Ioc 0 Real.pi := ⟨half_pos Real.pi_pos,half_le_self Real.pi_pos.le⟩

/-- Only graphs obeying the midpoint equation below unit height need a top test. -/
def Test (m : ℕ) (M : ℝ) : Prop :=
  ∀ G ∈ strip lo (hi M), (G mid ≤ 1 → H m G mid (G mid) = 0) → H m G Real.pi M ≤ 0

theorem solve (hm : 1 ≤ m) (hM : M ∈ Ioc 1 6) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hc : Test m M) :
    ∃ G ∈ strip lo (hi M), Solves m G := by
  have hM' : M ∈ Icc 1 6 := ⟨hM.1.le,hM.2⟩
  have w := cone hM'
  obtain ⟨G,hg,hf⟩ := fixed w.toWalls (update_cont hm w) (update_maps hm w)
  have he := fun {s} (hs : s ∈ Ioc 0 Real.pi) => alternative hm hM' hbM hg hf hs
  have htop : H m G Real.pi M ≤ 0 := by
    apply hc G hg
    intro h
    exact (he mid_mem).resolve_right fun h' => hM.1.not_le (h'.1.symm.trans_le h)
  refine ⟨G,hg,fun d hd => ?_⟩
  rcases he hd with h|⟨h,h'⟩
  · exact h
  rw [h] at h'
  have hle := (angle m w hg (show 0 ≤ M by linarith [hM.1])).2
    ⟨hd.1.le,hd.2⟩ (right_mem_Icc.mpr Real.pi_pos.le) hd.2
  exact (h'.not_le (hle.trans htop)).elim

#print axioms solve

end
end VortexM2.Arch
