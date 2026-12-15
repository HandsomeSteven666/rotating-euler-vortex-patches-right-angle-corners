import VortexM2.MomentsGroup

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

open Window (node node_zero node_mono step)

theorem small_block (ha : Tail.cut ≤ a) (hb : a*2 ≤ 1/8) :
    Block a (a/10) (a*2) 10 := by
  have hp := pc.trans_le ha
  exact ⟨ha,hb.trans (by linarith only [Real.pi_gt_three]),by positivity,by linarith only [hb],
    by linarith,Or.inl hb,by push_cast;ring⟩

theorem wide_block (ha : (1:ℝ)/8 ≤ a) (hb : a*2 ≤ 2) :
    Block a (a/80) (a*2) 80 := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha
  exact ⟨(by norm_num [Tail.cut] : Tail.cut ≤ (1:ℝ)/8).trans ha,
    hb.trans (by linarith only [Real.pi_gt_three]),by positivity,by linarith only [hb],
    by linarith only [hp],Or.inr (by linarith),by push_cast;ring⟩

theorem end_block : Block 2 ((Real.pi-2)/50) Real.pi 50 := by
  refine ⟨by norm_num [Tail.cut],le_rfl,by linarith only [Real.pi_gt_three],
    by linarith only [Real.pi_lt_d2],by linarith only [Real.pi_lt_d2],
    Or.inr (by linarith only [Real.pi_lt_d2]),?_⟩
  push_cast
  ring

def chain (F : ℝ → ℝ) (a : ℝ) (n k : ℕ) :=
  ∑ j ∈ Finset.range k, group F (node a j) (node a j/n) n

theorem chain_bound {k : ℕ} (ht : Test F) (ha : Tail.cut ≤ a) (hb : b ≤ Real.pi)
    (hf : node a k = b)
    (hp : ∀ x, a ≤ x → x*2 ≤ b → Block x (x/n) (x*2) n) :
    |(∫ s in a..b, F s) - chain F a n k| ≤ (k:ℝ)*(n*unit) := by
  have hx := node_mono (pc.trans_le ha)
  have he (j : ℕ) (hj : j < k) :
      |(∫ s in node a j..node a (j+1), F s) - group F (node a j) (node a j/n) n| ≤
      n*unit := by
    rw [step]
    exact group_bound ht (hp _ ((node_zero _).symm.trans_le (hx (Nat.zero_le j)))
      ((step _ _).symm.trans_le ((hx (show j+1 ≤ k from hj)).trans_eq hf)))
  have hv := merge ht (node a) (fun j => group F (node a j) (node a j/n) n) k
    (ha.trans_eq (node_zero a).symm) (hf.trans_le hb) hx he
  rw [node_zero,hf] at hv
  exact hv

end
end VortexM2.Moments
