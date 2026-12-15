import VortexM2.LogFitLogs

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}
open Bridge (R)

theorem heights (hk : k < count c) :
    gap ≤ step c k ∧ step c k ≤ R / 2 := by
  have hh : 0 < base c := by cases c <;> norm_num [base,gap]
  have hl : gap ≤ base c := by cases c <;> norm_num [base,gap]
  have hu : node (base c) (count c - 1) ≤ R/2 := by
    cases c <;> norm_num [count,node,base,gap,R]
  exact ⟨hl.trans ((Window.node_zero _).symm.trans_le
    (Window.node_mono hh (Nat.zero_le k))), (Window.node_mono hh (by omega)).trans hu⟩

def atNode (c : Block) (k : ℕ) (x : ℝ) := move c (step c k * (1+x))

theorem regular (hk : k < count c) (hx : x ∈ Icc (0:ℝ) 1) :
    Hol.Regular (atNode c k x) := by
  obtain ⟨hl,hu⟩ := heights hk
  have hh := Window.gi.trans_le hl
  have h₁ : step c k ≤ step c k * (1+x) := by
    linarith only [mul_nonneg hh.le hx.1]
  have h₂ : step c k * (1+x) ≤ 2*step c k := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 hh.le]
  have hm : gap ≤ 1/4 := by norm_num [gap]
  have hb := Bridge.big
  have hlow : gap ≤ step c k * (1+x) := hl.trans h₁
  have htop : step c k * (1+x) ≤ R := h₂.trans (by
    rw [mul_comm 2]
    exact (le_div_iff₀ (by norm_num)).mp hu)
  have mid : ∀ y : ℝ, 2 ≤ y → y ≤ R → Hol.Regular y := by
    intro y hy hy'
    exact ⟨⟨hm.trans (by linarith only [hy]), hy'⟩, (show gap ≤ y-1 from hm.trans (by linarith only [hy])).trans
      (le_abs_self _)⟩
  cases c <;> simp only [count] at hk
  · have hv : step small k ≤ 1/4 := (NearQuad.small_nodes hk).2
    exact ⟨⟨hlow,htop⟩, (show gap ≤ -(step small k * (1+x)-1) from
      hm.trans (by linarith only [hv,h₂])).trans (neg_le_abs _)⟩
  · have hv : step left k ≤ 1/4 := (NearQuad.small_nodes hk).2
    simp only [atNode,move]
    refine ⟨⟨hm.trans (by linarith only [hv,h₂]),by linarith only [hb,h₁,hh]⟩,?_⟩
    exact (show gap ≤ -(1-step left k * (1+x)-1) by linarith only [hlow]).trans (neg_le_abs _)
  · have hv : step right k ≤ 1/2 := (NearQuad.right_nodes hk).2
    simp only [atNode,move]
    refine ⟨⟨by linarith only [hlow],by linarith only [hb,hv,h₂]⟩,?_⟩
    exact (show gap ≤ 1+step right k * (1+x)-1 by linarith only [hlow]).trans (le_abs_self _)
  · exact mid _ ((NearQuad.top_nodes hk).1.trans h₁) htop
  · have h := Window.node_mono (a:=8) (by norm_num) (Nat.zero_le k)
    rw [Window.node_zero] at h
    exact mid _ ((le_trans (by norm_num : (2:ℝ) ≤ 8) h).trans h₁) htop

end
end VortexM2.LogFit
