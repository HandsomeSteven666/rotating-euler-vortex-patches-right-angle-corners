import VortexM2.RidgeScore
import Mathlib.Data.Real.Pi.Bounds

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

def tick : ℝ := Real.pi/128^3
def node (i : ℕ) : ℝ := tick*i^3

theorem tick_pos : 0 < tick := by unfold tick; positivity
theorem node_pos (hi : 0 < i) : 0 < node i := mul_pos tick_pos (by positivity)
theorem node_mono : Monotone node := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _) tick_pos.le
theorem node_last : node 128 = Real.pi := by norm_num [node,tick]

theorem range_node (h : j ∈ Ioc 0 128) : node j ∈ Ioc 0 Real.pi :=
  ⟨node_pos h.1,(node_mono h.2).trans_eq node_last⟩

theorem locate (hd : d ∈ Ioc (1/100) Real.pi) :
    ∃ i ∈ Ico 18 128, d ∈ Icc (node i) (node (i+1)) := by
  have he : node 18 < d := by
    norm_num [node,tick]
    linarith only [Real.pi_lt_d2,hd.1]
  have hh (j : ℕ) (hj : 18 ≤ j) (hu : d ≤ node j) :
      ∃ i ∈ Ico 18 j, d ∈ Icc (node i) (node (i+1)) := by
    induction j, hj using Nat.le_induction with
    | base => exact (not_le.mpr he hu).elim
    | succ j hj ih =>
      rcases le_total d (node j) with h|h
      · obtain ⟨i,hi,hx⟩ := ih h
        exact ⟨i,⟨hi.1,lt_trans hi.2 (by omega)⟩,hx⟩
      exact ⟨j,⟨hj,by omega⟩,⟨h,hu⟩⟩
  exact hh 128 (by decide) (hd.2.trans_eq node_last.symm)

def Covers (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i ∈ Ico 3 128, 0 < bottom (box m i) ∧
    ∀ s ∈ Icc (node i) (node (i+1)), Enclosed (box m i) s (F s) ∧ Weigh m (box m i) (F s)

end
end VortexM2.Ridge
