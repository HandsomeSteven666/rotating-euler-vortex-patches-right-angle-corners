import VortexM2.NearQuadRule

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

open FarQuad (rule error scaled quadrature)
open Window (node node_zero node_mono step)
variable {n : ℕ}

theorem cost (ha : 0 < a) (hf : node a n = b) (hi : IntervalIntegrable F volume a b)
    (he : ∀ j < n, let h := node a j;
      |(∫ t in (1:ℝ)..2, F (h*t)) - rule (fun t => F (h*t))| ≤ c) :
    |(∫ u in a..b, F u) - quadrature F a n| ≤ (b-a)*c := by
  subst b
  have hr : a ≤ node a n := (node_zero _).symm.trans_le (node_mono ha (Nat.zero_le _))
  have hj (k : ℕ) (hk : k < n) : IntervalIntegrable F volume (node a k) (node a (k+1)) := by
    apply hi.mono_set
    rw [uIcc_of_le (node_mono ha (Nat.le_succ k)),uIcc_of_le hr]
    exact Icc_subset_Icc ((node_zero _).symm.trans_le (node_mono ha (Nat.zero_le _)))
      (node_mono ha hk)
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a:=node a) (n:=n) hj
  rw [node_zero] at hh
  rw [← hh,quadrature,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range n, (node a (j+1)-node a j)*c := by
      apply Finset.sum_le_sum
      intro j h
      rw [step,show node a j*2-node a j = node a j by ring,mul_comm (node a j) 2]
      exact scale_error (h:=node a j) (by unfold node;positivity)
        (he j (Finset.mem_range.mp h))
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub,node_zero]

theorem small_nodes {j : ℕ} (hj : j < 47) :
    Window.gap ≤ node Window.gap j ∧ node Window.gap j ≤ 1/4 := by
  exact ⟨(node_zero _).symm.trans_le (node_mono Window.gi (Nat.zero_le j)),
    (node_mono Window.gi (show j ≤ 46 by omega)).trans (by norm_num [node,Window.gap])⟩

theorem right_nodes {j : ℕ} (hj : j < 48) :
    Window.gap ≤ node Window.gap j ∧ node Window.gap j ≤ 1/2 := by
  exact ⟨(node_zero _).symm.trans_le (node_mono Window.gi (Nat.zero_le j)),
    (node_mono Window.gi (show j ≤ 47 by omega)).trans (by norm_num [node,Window.gap])⟩

theorem top_nodes {j : ℕ} (hj : j < 2) : 2 ≤ node 2 j ∧ node 2 j ≤ 4 :=
  ⟨(node_zero _).symm.trans_le (node_mono two_pos (Nat.zero_le j)),
    (node_mono two_pos (show j ≤ 1 by omega)).trans (by norm_num [node])⟩

end
end VortexM2.NearQuad
