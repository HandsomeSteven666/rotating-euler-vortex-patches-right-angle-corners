import VortexM2.FastQNumber

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}
open Fine (scale scale_pos)
variable {H : Poly} {j : ℕ} {α β : ℤ} {e : List ℕ}

open LogFit (Block step input total)
open PlaneFit (site)
variable {ε : ℝ}

def piece (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) : ℝ :=
  Fine.weight i * (step b k *
    Primitive.plane ((midpoint e j:ℝ)/unit) (site b k i) (q c (input j b k i)))

def result (c e : List ℕ) (j : ℕ) := total (piece c e j) + out e j

def Values (c e : List ℕ) (ε : ℝ) := ∀ j < 176, |result c e j| ≤ 68*ε

theorem result_error (hm : H.length ≤ 32) (hj : j < 176)
    (ht : passes c H α β e j = true) :
    |PlaneFit.evaluate (q c) H (reduced α) (reduced β) j - result c e j| ≤ 1/2^96 := by
  have he : midpoint e j = run c (Fine.zi j) := by
    rw [passes,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1
  have hh : piece c e j = PlaneFit.contribution (q c) j := by
    funext b k i
    rw [piece, he]
    rfl
  rw [result,hh,PlaneFit.evaluate,PlaneFit.assembled,add_sub_add_left_eq_sub]
  exact edge_error hm hj ht

theorem values (hε : residualCap ≤ ε) (hm : H.length ≤ 32)
    (ht : ∀ j : Fin 176, passes c H α β e j = true) (h : Values c e ε) :
    PlaneFit.Values (q c) H ε (reduced α) (reduced β) := by
  intro j hj
  have he := (abs_add_le _ _).trans (add_le_add
    (result_error hm hj (ht ⟨j,hj⟩)) (h j hj))
  rw [sub_add_cancel] at he
  exact he.trans (by linarith only [hε,show (1:ℝ)/2^96 ≤ residualCap by norm_num [residualCap]])

end
end VortexM2.FastQ
