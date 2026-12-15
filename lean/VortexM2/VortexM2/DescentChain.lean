import VortexM2.NewtonBall
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}

def Next (a : X → ℝ) (x y : X) := dist x y + a y ≤ a x

theorem Next.self (a : X → ℝ) (x : X) : Next a x x := by simp [Next]
theorem Next.value (h : Next a x y) : a y ≤ a x :=
  (le_add_of_nonneg_left dist_nonneg).trans h
theorem Next.trans (h : Next a x y) (k : Next a y z) : Next a x z := by
  unfold Next at *
  linarith only [h,k,dist_triangle x y z]

theorem pick (ha : ∀ x, 0 ≤ a x) (x : X) (n : ℕ) :
    ∃ y, Next a x y ∧ ∀ z, Next a x z → a y ≤ a z + 1 / ((n:ℝ)+1) := by
  let S := a '' {y | Next a x y}
  have hS : S.Nonempty := ⟨a x,x,Next.self a x,rfl⟩
  have hB : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact ha z
  obtain ⟨_,⟨y,hy,rfl⟩,hb⟩ := exists_lt_of_csInf_lt hS
    (lt_add_of_pos_right (sInf S) (show (0:ℝ)<1/((n:ℝ)+1) by positivity))
  exact ⟨y,hy,fun z hz => hb.le.trans (add_le_add
    (csInf_le hB (show a z ∈ S from ⟨z,hz,rfl⟩)) le_rfl)⟩

theorem chain {u : ℕ → X} (h : ∀ n, Next a (u n) (u (n+1))) {n m : ℕ}
    (hnm : n ≤ m) : Next a (u n) (u m) := by
  induction hnm with
  | refl => exact Next.self a _
  | step _ ih => exact ih.trans (h _)

theorem cauchy (ha : ∀ x, 0 ≤ a x) {u : ℕ → X}
    (h : ∀ n, Next a (u n) (u (n+1))) : CauchySeq u := by
  let b := fun n => a (u n)
  have hb : Antitone b := fun _ _ he => (chain h he).value
  have hl : BddBelow (range b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact ha _
  apply cauchySeq_of_le_tendsto_0' (fun n => b n - ⨅ m, b m)
  · intro n m hn
    have hnm : dist (u n) (u m) + b m ≤ b n := chain h hn
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (ciInf_le hl m)).trans hnm)
  simpa only [sub_self] using (tendsto_atTop_ciInf hb hl).sub_const (⨅ m, b m)

end
end VortexM2.Descent
