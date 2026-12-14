import VortexM2.GridBrouwer
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Lattice

/-! A fixed point principle in the product topology. On a prescribed finite
set of coordinates a monotone extension by running maxima is a retraction.
Compactness then enforces all infinitely many coordinates simultaneously. -/
open Set
namespace VortexM2.Band
noncomputable section

def strip (L U : ℝ → ℝ) := Icc L U ∩ {G | Monotone G}

structure Walls (L U : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  Lmono : Monotone L
  Umono : Monotone U
  low : ∀ d, 0 ≤ L d
  high : ∀ d, U d ≤ M
  order : L ≤ U

variable {L U : ℝ → ℝ} {M : ℝ}

theorem compact (L U : ℝ → ℝ) : IsCompact (strip L U) := by
  have he : {G : ℝ → ℝ | Monotone G} = ⋂ x : ℝ, ⋂ y : ℝ, ⋂ (_ : x ≤ y), {G | G x ≤ G y} := by
    ext G
    simp only [mem_iInter,mem_setOf_eq]
    exact ⟨fun h _ _ hxy => h hxy,fun h _ _ hxy => h _ _ hxy⟩
  unfold strip
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y))

open GridProof
variable (s : Finset ℝ) [Nonempty (↥s)]
def level (M : ℝ) (x : s → ℝ) (d : ℝ) :=
  (Finset.univ : Finset (↥s)).sup' (by exact Finset.univ_nonempty)
    (fun i => if (i:ℝ) ≤ d then M * x i else 0)

def extend (M : ℝ) (L U : ℝ → ℝ) (x : s → ℝ) (d : ℝ) :=
  max (L d) (min (U d) (level s M x d))

theorem extend_cont (L U : ℝ → ℝ) (M : ℝ) : Continuous (extend s M L U) := by
  apply continuous_pi
  intro d
  refine continuous_const.max (continuous_const.min ?_)
  let f (i : ↥s) (x : s → ℝ) := if (i:ℝ) ≤ d then M * x i else 0
  refine Continuous.finset_sup'_apply (f := f) Finset.univ_nonempty ?_
  intro i _
  by_cases h : (i:ℝ) ≤ d
  · simp only [f,if_pos h]; exact continuous_const.mul (continuous_apply i)
  · simp only [f,if_neg h]; exact continuous_const

theorem extend_mem (w : Walls L U M) :
    MapsTo (extend s M L U) (Box (↥s)) (strip L U) := by
  intro x hx
  refine ⟨⟨fun d => le_max_left _ _,fun d => max_le (w.order d) (min_le_left _ _)⟩,?_⟩
  intro d e he
  apply max_le_max (w.Lmono he)
  apply min_le_min (w.Umono he)
  apply Finset.sup'_le
  intro i hi
  apply le_trans _ (Finset.le_sup' (f := fun j : ↥s => if (j:ℝ) ≤ e then M*x j else 0) hi)
  by_cases h : (i:ℝ) ≤ d
  · rw [if_pos h,if_pos (h.trans he)]
  rw [if_neg h]
  split
  · exact mul_nonneg w.pos.le (hx.1 i)
  · exact le_rfl

theorem extend_eval (w : Walls L U M) {G : ℝ → ℝ} (hg : G ∈ strip L U) (i : ↥s) :
    extend s M L U (fun j => G j / M) i = G i := by
  have hl : level s M (fun j => G j / M) i = G i := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      split
      · rename_i h
        rw [mul_div_cancel₀ _ w.pos.ne']
        exact hg.2 h
      exact (w.low i).trans (hg.1.1 i)
    · have he := Finset.le_sup' (f := fun j : ↥s => if (j:ℝ) ≤ (i:ℝ) then M*(G j/M) else 0)
        (Finset.mem_univ i)
      rw [if_pos le_rfl,mul_div_cancel₀ _ w.pos.ne'] at he
      exact he
  rw [extend,hl,min_eq_right (hg.1.2 i),max_eq_right (hg.1.1 i)]

variable {s}
theorem fixed (w : Walls L U M) {R : (ℝ → ℝ) → ℝ → ℝ}
    (hc : ContinuousOn R (strip L U)) (hr : MapsTo R (strip L U) (strip L U)) :
    ∃ G ∈ strip L U, R G = G := by
  classical
  let S := strip L U
  let F (d : ℝ) := {G | G ∈ S ∧ R G d = G d}
  have hclosed (d : ℝ) : IsClosed (F d) := (compact L U).isClosed.isClosed_eq
    ((continuousOn_pi.mp hc) d) (continuous_apply d).continuousOn
  have hf (u : Finset ℝ) : (S ∩ ⋂ d ∈ u, F d).Nonempty := by
    let s := insert (0:ℝ) u
    letI : Nonempty (↥s) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
    let f (x : s → ℝ) (i : ↥s) := R (extend s M L U x) i / M
    have hfe : ContinuousOn f (Box (↥s)) := by
      apply continuousOn_pi.mpr
      intro i
      exact (((continuousOn_pi.mp hc) i).comp (extend_cont s L U M).continuousOn
        (extend_mem s w)).div_const M
    have hfm : MapsTo f (Box (↥s)) (Box (↥s)) := by
      intro x hx
      have hv := hr (extend_mem s w hx)
      exact ⟨fun i => div_nonneg ((w.low i).trans (hv.1.1 i)) w.pos.le,
        fun i => (div_le_one w.pos).mpr ((hv.1.2 i).trans (w.high i))⟩
    obtain ⟨x,hx,hfix⟩ := brouwer hfe hfm
    let G := extend s M L U x
    have hg : G ∈ S := extend_mem s w hx
    refine ⟨G,hg,mem_iInter.mpr (fun d => mem_iInter.mpr fun hd => ⟨hg,?_⟩)⟩
    have he := extend_eval s w (hr hg) ⟨d,Finset.mem_insert_of_mem hd⟩
    change extend s M L U (f x) d = R G d at he
    rw [hfix] at he
    exact he.symm
  obtain ⟨G,hg,he⟩ := (compact L U).inter_iInter_nonempty F hclosed hf
  exact ⟨G,hg,funext (fun d => (mem_iInter.mp he d).2)⟩

#print axioms fixed
end
end VortexM2.Band
