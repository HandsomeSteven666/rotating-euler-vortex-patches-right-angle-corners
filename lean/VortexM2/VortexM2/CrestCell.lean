import VortexM2.CrestSample

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

theorem low {u r : ℕ} (h : Fits x u r) (hy : 0 ≤ y) (hl : x ≤ y) : (↑(u-r):ℝ) ≤ y := by
  rcases le_total r u with he|he
  · rw [Nat.cast_sub he]
    exact h.1.trans hl
  rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
  exact hy

theorem high {u r n : ℕ} (h : Fits x u r) (hy : y ≤ n) (hl : y ≤ x) :
    (y:ℝ) ≤ ↑(min n (u+r)) := by
  rw [Nat.cast_min,Nat.cast_add]
  exact le_min hy (hl.trans h.2)

theorem val_anti : Antitone val := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) pp.le

theorem weight_anti (m : ℕ) : Antitone (fun t => P*Sector.weight m t) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity)))) pp.le

theorem cell (h : Sample m i a) (g : Sample m (i+1) b)
    (hi : i ∈ Ico 3 128) (hs : s ∈ Icc (node i) (node (i+1)))
    (hy : y ∈ Icc a b) (hp : 0 ≤ y) :
    Enclosed (box m i) s y ∧ Weigh m (box m i) y := by
  have hn := node_pos (lt_of_lt_of_le (by decide : 0 < 3) hi.1)
  have he := (node_mono (show i+1 ≤ 128 from hi.2)).trans_eq node_last
  have hu := hn.le.trans hs.1
  have hv := hs.2.trans he
  have hc : coord (node i) ≤ coord s := mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hn.le hv hs.1) 1) pp.le
  have hd : coord s ≤ coord (node (i+1)) := mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hu he hs.2) 1) pp.le
  have hz : coord s ≤ (↑(2*prec):ℝ) := by
    rw [coord,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith only [Real.neg_one_le_cos s]) pp.le
  have hl : val y ≤ P := mul_le_of_le_one_right pp.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hw : P*Sector.weight m y ≤ P := mul_le_of_le_one_right pp.le (Sector.weight_le m hp)
  refine ⟨⟨⟨low h.angleFit (mul_nonneg pp.le (sub_nonneg.mpr (Real.cos_le_one s))) hc,
      high g.angleFit hz hd⟩,⟨low g.expFit (val_pos y).le (val_anti hy.2),
      high h.expFit hl (val_anti hy.1)⟩,val_pos y,?_,?_⟩,
    low g.wFit (mul_nonneg pp.le (Real.exp_pos _).le) (weight_anti m hy.2),
    high h.wFit hw (weight_anti m hy.1)⟩
  · exact Nat.cast_le.mpr (min_le_left _ _)
  rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul]
  exact Nat.cast_le.mpr (min_le_left _ _)

end
end VortexM2.Crest
