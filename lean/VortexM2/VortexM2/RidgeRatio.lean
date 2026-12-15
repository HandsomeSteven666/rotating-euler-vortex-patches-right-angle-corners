import VortexM2.RidgeCorners
import VortexM2.RidgeDiff

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem round_up (r n : ℕ) {q : ℕ} (hq : 0 < (q:ℝ)) :
    (r:ℝ) / q * n ≤ 1 + ↑(r*n/q) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  have hn : r*n ≤ (1+r*n/q)*q := by
    rw [add_mul,one_mul,add_comm]
    exact (Nat.lt_div_mul_add (by exact_mod_cast hq)).le
  exact_mod_cast hn

theorem diff_div {v w e : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hd : x-v ≤ e) (hs : e*(w-v) ≤ 0) : x/v ≤ (w+e)/w := by
  rw [div_le_div_iff₀ hv hw]
  linarith only [mul_le_mul_of_nonneg_right hd hw.le,hs]

theorem diff_ratio (h : Frame D c a) (g : Frame S k b) (hb : 0 < bottom S) :
    0 < (den D S:ℝ) ∧ H c a k b / (P^2*N k b) ≤
      (↑(den D S + addend D S - subtrahend D S):ℝ) / ↑(den D S) := by
  have hy := mul_le_mul_of_nonneg_left g.low (sq_nonneg P)
  have hz := mul_le_mul_of_nonneg_left g.high (sq_nonneg P)
  have hp : 0 < P^2*(bottom S:ℝ) := mul_pos (sq_pos_of_pos pp) (by exact_mod_cast hb)
  have hp' := hp.trans_le hy
  have hd : 0 < (den D S:ℝ) := by
    unfold den
    split <;> rw [Nat.cast_mul,Nat.cast_pow]
    · exact hp
    exact hp'.trans_le hz
  refine ⟨hd,(diff_div hp' hd (difference h g) ?_).trans (div_le_div_of_nonneg_right ?_ hd.le)⟩
  · unfold den
    split
    · rename_i hl
      rw [Nat.cast_mul,Nat.cast_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr hl)) (sub_nonpos.mpr hy)
    rename_i hl
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hl)))
      (sub_nonneg.mpr hz)
  rw [← add_sub_assoc,← Nat.cast_add]
  exact le_trunc _ _

theorem ratio (h : Frame D c a) (g : Frame S k b) (hb : 0 < bottom S) :
    H c a k b / (P^2*N k b) * L ≤ (majorRatio D S:ℝ) := by
  obtain ⟨hd,he⟩ := diff_ratio h g hb
  have hp : 0 < (↑(prec^2*bottom S):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_pos (sq_pos_of_pos pp) (by exact_mod_cast hb)
  have hf : H c a k b / (P^2*N k b) ≤ (ceiling D S:ℝ) / ↑(prec^2*bottom S) := by
    refine div_le_div₀ (Nat.cast_nonneg _) (H_le h g) hp ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left g.low (sq_nonneg P)
  unfold majorRatio
  dsimp only
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_min,add_min]
  exact le_min ((mul_le_mul_of_nonneg_right hf lp.le).trans (round_up _ _ hp))
    ((mul_le_mul_of_nonneg_right he lp.le).trans (round_up _ _ hd))

end
end VortexM2.Ridge
