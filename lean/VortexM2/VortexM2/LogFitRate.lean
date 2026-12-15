import VortexM2.LogFitApprox

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

def terms (k : ℕ) := if k ≤ 2 then 122 else 192 / (k-1) + 1

def den (k : ℕ) := scale * 2^k

theorem den_pos (k : ℕ) : 0 < den k := by unfold den scale; positivity

theorem fit (h : 3*a' ≤ b') (hd : den k ≤ b') (ha : a' ≤ 2*scale) :
    |Real.log ((1 + (a':ℝ)/b')/(1 - (a':ℝ)/b')) -
      (approx a' b' (terms k):ℝ) / scale| ≤ 6 / scale := by
  have hb := (den_pos k).trans_le hd
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have hm : (a':ℝ)/b' ∈ Icc (0:ℝ) (1/3) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ hp (by norm_num), one_mul, mul_comm]
    exact_mod_cast h
  apply sound hb rfl hm
  unfold terms
  split_ifs with hk
  · exact tail_full hm
  have ht : a' * 2^(k-1) ≤ b' := by
    refine (Nat.mul_le_mul_right _ ha).trans (le_trans ?_ hd)
    unfold den
    rw [mul_comm 2 scale, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hn : 192 ≤ (k-1) * (192 / (k-1) + 1) := by
    rw [mul_add, mul_one, mul_comm (k-1)]
    exact (Nat.lt_div_mul_add (by omega : 0 < k-1)).le
  refine tail_short hn ⟨hm.1, ?_⟩
  rw [div_le_div_iff₀ hp (by positivity), one_mul]
  exact_mod_cast ht

end
end VortexM2.LogFit
