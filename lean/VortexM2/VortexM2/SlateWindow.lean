import VortexM2.SlateEntries

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X Y : ℕ}

def initial (j m : ℕ) : ℤ := if m < j then (radix:ℤ)-1 else 0

theorem initial_eq (hj : j ≤ n) : form n (initial j) = (radix:ℤ)^j-1 := by
  induction n,hj using Nat.le_induction with
  | base =>
    have hh : form j (initial j) = form j (fun _ => (radix:ℤ)-1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [initial,if_pos (Finset.mem_range.mp hm)]
    rw [hh,← geom,mul_comm (form j (fun _ => 1)),← form_mul]
    simp only [mul_one]
  | succ n hn ih =>
    rw [form_truncate,initial.eq_def j n,if_neg (not_lt.mpr hn),zero_mul,add_zero,ih]

theorem initial_rep (hj : j ≤ 91) : rep (initial j) (radix^j-1) := by
  have h : 1 ≤ radix^j := Nat.one_le_pow _ _ width_pos
  rw [rep,initial_eq hj,Nat.cast_sub h,Nat.cast_pow,Nat.cast_one]

def window (i j m : ℕ) : ℤ := if i ≤ m ∧ m < j then (radix:ℤ)-1 else 0

theorem window_rep (hi : i ≤ j) (hj : j ≤ 91) : rep (window i j) (radix^j-radix^i) := by
  have hp : 1 ≤ radix^i := Nat.one_le_pow _ _ width_pos
  have hv : 1 ≤ radix^j := Nat.one_le_pow _ _ width_pos
  rw [show radix^j-radix^i = (radix^j-1)-(radix^i-1) by omega]
  have hg : (1:ℤ) < radix := by exact_mod_cast width_gt
  have hh (k : ℕ) (_ : k < 91) : initial i k ≤ initial j k := by
    unfold initial;split_ifs <;> omega
  apply ((initial_rep hj).sub (initial_rep (hi.trans hj)) hh).congr
  intro m _
  unfold initial window
  split_ifs <;> omega

def crop (i j : ℕ) (f : ℕ → ℤ) (m : ℕ) := if i ≤ m ∧ m < j then f m else 0

theorem crop_rep (hi : i ≤ j) (hj : j ≤ 91) (hx : rep f X) (hf : digits f) :
    rep (crop i j f) (X &&& (radix^j-radix^i)) := by
  have hw : digits (window i j) := by
    intro m _
    rw [window];split <;> decide +kernel
  apply (hx.land (window_rep hi hj) hf hw).congr
  intro m hm
  have h := hf m hm
  rw [window,crop]
  split
  · rw [show ((radix:ℤ)-1).toNat = 2^84-1 by decide +kernel]
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow
      (show (f m).toNat < 2^84 by change (f m).toNat < radix;omega),Int.toNat_of_nonneg h.1]
  simp

end
end VortexM2.Slate
