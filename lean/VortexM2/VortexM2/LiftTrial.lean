import VortexM2.LiftStep

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


variable {ts : List ℝ}

theorem base_le (m : ℕ) (M : ℝ) (L U G : ℝ → ℝ) (ts : List ℝ) (d : ℝ) :
    update m M L U G d ≤ raiseAt m M L U ts G d := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact ih.trans (le_max_left _ _)

theorem trial_le (m : ℕ) (M : ℝ) (L U G : ℝ → ℝ) (ht : t ∈ ts) (d : ℝ) :
    trial m U G d t ≤ raiseAt m M L U ts G d := by
  induction ts with
  | nil => simp at ht
  | cons u ts ih =>
    rcases List.mem_cons.mp ht with rfl|h
    · exact le_max_right _ _
    exact (ih h).trans (le_max_left _ _)

theorem test_nonpos (hf : raiseAt m M L U ts G = G)
    (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ ts) (hu : t ≤ U d) (hl : G d < t) :
    H m G d t ≤ 0 := by
  have h := trial_le m M L U G ht d
  have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
  rw [hf,trial,if_pos hu,hx] at h
  linarith only [(min_le_iff.mp h).resolve_left hl.not_le]

theorem from_trial (hd : d ∈ Ioc 0 Real.pi) (hp : 0 < G d)
    (h : G d ≤ raiseAt m M L U ts G d) (hw : update m M L U G d < G d) :
    ∃ t ∈ ts, G d ≤ t ∧ t ≤ U d ∧ 0 ≤ H m G d t := by
  induction ts with
  | nil => exact (hw.not_le h).elim
  | cons t ts ih =>
    rcases le_max_iff.mp h with hb|ha
    · obtain ⟨x,hx,h'⟩ := ih hb
      exact ⟨x,List.mem_cons_of_mem _ hx,h'⟩
    have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
    by_cases hu : t ≤ U d
    · rw [trial,if_pos hu,hx,le_min_iff] at ha
      exact ⟨t,by simp,ha.1,hu,by linarith only [ha.2]⟩
    rw [trial,if_neg hu] at ha
    exact (hp.not_le ha).elim

theorem level_cut (e : Cone L U M κ) (hg : G ∈ strip L U)
    (hf : raiseAt m M L U ts G = G) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t ∈ ts) (h0 : 0 < t) (hl : G d ≤ t) (hu : t ≤ U d)
    (hs : 0 ≤ H m G d t) : Cut G d t := by
  refine ⟨fun _ _ h => (hg.2 h.le).trans hl,?_⟩
  intro s h he
  have hh := strict_angle m e hg h0 ⟨hd.1.le,hd.2⟩ ⟨h.1.le,h.2⟩ he
  exact le_of_not_gt (fun hu' => (hs.trans_lt hh).not_le
    (test_nonpos hf h ht (hu.trans (e.Umono he.le)) hu'))

end
end VortexM2.Lift
