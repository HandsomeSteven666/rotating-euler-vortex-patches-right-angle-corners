import VortexM2.ProbePinned
import VortexM2.ArchPatch

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


/-- Test the residual at a prescribed height. Changes at a coordinate are
    allowed only when the upper wall there admits that height. -/
def trial (m : ℕ) (U G : ℝ → ℝ) (d t : ℝ) : ℝ :=
  if t ≤ U d then min t (G d + H m G (clampPhase d) t) else 0

def raiseAt (m : ℕ) (M : ℝ) (L U : ℝ → ℝ) :
    List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [] => update m M L U
  | t :: ts => fun G d => max (raiseAt m M L U ts G d) (trial m U G d t)

variable {ts : List ℝ}

theorem raise_cont (hm : 1 ≤ m) (e : Cone L U M κ) (ht : ∀ t ∈ ts, 0 < t) :
    ContinuousOn (raiseAt m M L U ts) (strip L U) := by
  induction ts with
  | nil => exact update_cont hm e
  | cons t ts ih =>
    apply continuousOn_pi.mpr
    intro d
    refine ((continuousOn_pi.mp (ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)))) d).sup ?_
    unfold trial
    by_cases h : t ≤ U d
    · simp only [if_pos h]
      exact continuousOn_const.inf ((continuous_apply d).continuousOn.add
        (continuous_H hm e (clampPhase d).2 (ht t (by simp)).le))
    simp only [if_neg h]
    exact continuousOn_const

theorem raise_maps (hm : 1 ≤ m) (e : Cone L U M κ) (ht : ∀ t ∈ ts, 0 < t) :
    MapsTo (raiseAt m M L U ts) (strip L U) (strip L U) := by
  intro G hg
  induction ts with
  | nil => exact update_maps hm e hg
  | cons t ts ih =>
    have h := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    simp only [raiseAt]
    refine ⟨⟨fun d => (h.1.1 d).trans (le_max_left _ _), fun d => max_le (h.1.2 d) ?_⟩,?_⟩
    · unfold trial
      split
      · rename_i he
        exact (min_le_left _ _).trans he
      exact (e.low d).trans (e.order d)
    intro a b hab
    refine max_le ((h.2 hab).trans (le_max_left _ _)) ?_
    dsimp only [trial]
    by_cases ha : t ≤ U a
    · rw [if_pos ha,if_pos (ha.trans (e.Umono hab))]
      have hi : (clampPhase a:ℝ) ≤ clampPhase b := max_le_max le_rfl (min_le_min le_rfl hab)
      exact le_max_of_le_right (min_le_min le_rfl (add_le_add (hg.2 hab)
        ((angle m e hg (ht t (by simp)).le).2 (clampPhase a).2 (clampPhase b).2 hi)))
    rw [if_neg ha]
    exact le_max_of_le_left ((e.low b).trans (h.1.1 b))

theorem exists_raised (hm : 1 ≤ m) (e : Cone L U M κ) (ht : ∀ t ∈ ts, 0 < t) :
    ∃ G ∈ strip L U, raiseAt m M L U ts G = G :=
  fixed e.toWalls (raise_cont hm e ht) (raise_maps hm e ht)

end
end VortexM2.Lift
