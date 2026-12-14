import VortexM2.WallData
import VortexM2.WallPoly

open Set
namespace VortexM2.Wall
noncomputable section

def config (m : ℕ) : Pair :=
  if m = 5 then box5 else if m = 6 then box6 else if m = 7 then box7 else box8

def cut (w : Pair) : ℝ := 1/(w.divisor:ℝ)

structure Bounds (w : Pair) : Prop where
  range : cut w ∈ Icc (1/10000) (1/1000)
  low : ∀ z ∈ Icc (0:ℝ) 1, 64/100 ≤ P w.low z
  high : ∀ z ∈ Icc (0:ℝ) 1, P w.high z ≤ 11/10
  order : ∀ z ∈ Icc (0:ℝ) 1, P w.low z ≤ P w.high z
  dl : ∀ z ∈ Icc (0:ℝ) 1, 2/5 ≤ P (slopePoly w.low) z
  du : ∀ z ∈ Icc (0:ℝ) 1, 2/5 ≤ P (slopePoly w.high) z
  cap : P w.high 1 ≤ 962/1000
  tip : ∀ z ∈ Icc (0:ℝ) (1/8), 9405/10000 ≤ P w.low z
  localL : ∀ z ∈ Icc (0:ℝ) (1/6), 92/100 ≤ P w.low z
  localU : ∀ z ∈ Icc (0:ℝ) (1/6), P w.high z ≤ 105/100
  targetL : ∀ z ∈ Icc (0:ℝ) (1/20), P w.low z ≤ 1
  targetU : ∀ z ∈ Icc (0:ℝ) (1/20), 992/1000 ≤ P w.high z

theorem checked {w : Pair} (hg : shape w = true) (he : corner w = true) : Bounds w := by
  simp only [shape,corner,Bool.and_eq_true,decide_eq_true_eq] at hg he
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,hl⟩,hu⟩,ho⟩,hdl⟩,hdu⟩,hp⟩ := hg
  obtain ⟨⟨⟨⟨ht,hll⟩,hlu⟩,h0⟩,h9⟩ := he
  constructor
  · have h1' : (1000:ℝ) ≤ w.divisor := by exact_mod_cast h1
    have h2' : (w.divisor:ℝ) ≤ 10000 := by exact_mod_cast h2
    exact ⟨one_div_le_one_div_of_le (by linarith) h2',one_div_le_one_div_of_le (by norm_num) h1'⟩
  · intro z hz
    convert lower hl (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · intro z hz
    convert upper (l := 11000) hu (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · intro z hz
    have hh := scan_ok ho (by decide) (by decide) (z := z) (by norm_num; exact hz)
    simp only [sum_val,mul_val,Int.cast_zero,Int.cast_neg,Int.cast_one] at hh
    exact div_le_div_of_nonneg_right (by linarith) pos_unit.le
  · intro z hz
    convert lower hdl (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · intro z hz
    convert lower hdu (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · have hh := test_ok hp (by decide) (z := 1) (by norm_num)
    rw [P,div_le_iff₀ pos_unit]
    norm_num [mul_val,unit,tick] at hh ⊢
    linarith
  · intro z hz
    exact lower ht (by decide) (by decide) (z := z) (by norm_num; exact hz)
  · intro z hz
    convert lower hll (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · intro z hz
    convert upper (l := 10500) hlu (by decide) (by decide) (z := z) (by norm_num; exact hz) using 1
    norm_num
  · intro z hz
    have hh := test_ok h0 (by decide) (z := z) (by norm_num; exact hz)
    rw [P,div_le_iff₀ pos_unit]
    norm_num [mul_val,unit,tick] at hh ⊢
    linarith
  · intro z hz
    have hh := test_ok h9 (by decide) (z := z) (by norm_num; exact hz)
    rw [P,le_div_iff₀ pos_unit]
    norm_num [unit,tick] at hh ⊢
    linarith

theorem bounds (m : ℕ) : Bounds (config m) := by
  unfold config
  split
  · exact checked shape5 corner5
  split
  · exact checked shape6 corner6
  split
  · exact checked shape7 corner7
  exact checked shape8 corner8

#print axioms bounds
end
end VortexM2.Wall
