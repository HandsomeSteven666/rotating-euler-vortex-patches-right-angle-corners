import VortexM2.SlatePacked

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X Y : ℕ}

def shortWord (f : ℕ → ℤ) := ∀ i < 91, 0 ≤ f i ∧ f i < (highBit:ℤ)

theorem shortWord.valid (h : shortWord f) : digits f := by
  intro i hi
  exact ⟨(h i hi).1,(h i hi).2.trans (by decide +kernel)⟩

theorem top_bit {q : ℕ} (hq : q < radix) :
    q &&& highBit = if highBit ≤ q then highBit else 0 := by
  have he : q.testBit 83 = decide (highBit ≤ q) := by
    rcases le_or_gt highBit q with h|h
    · have hl : q-highBit < 2^83 := by
        have ht : radix = highBit+highBit := by decide +kernel
        change q-highBit < highBit
        omega
      have hu := Nat.testBit_two_pow_add_eq (q-highBit) 83
      rw [Nat.testBit_lt_two_pow hl] at hu
      rw [show 2^83+(q-highBit)=q from Nat.add_sub_of_le h] at hu
      simpa only [decide_eq_true h] using hu
    simp only [Nat.testBit_lt_two_pow (show q < 2^83 from h),decide_eq_false (not_le.mpr h)]
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  by_cases hn : n = 83
  · subst n
    rw [he]
    split <;> simp_all only [highBit,Nat.testBit_two_pow_self,Nat.zero_testBit,decide_eq_true_eq,
      Bool.and_true,decide_eq_false_iff_not,not_false_eq_true]
  have hh : highBit.testBit n = false := Nat.testBit_two_pow_of_ne (Ne.symm hn)
  rw [hh,Bool.and_false]
  split <;> simp only [hh,Nat.zero_testBit]

def selectBit (f g : ℕ → ℤ) (i : ℕ) : ℤ := if g i ≤ f i then 1 else 0

theorem mark_rep (hx : rep f X) (hy : rep g Y) (hf : shortWord f) (hg : shortWord g) :
    rep (fun i => (highBit:ℤ)*selectBit f g i) ((X+flags-Y) &&& flags) := by
  have hr : rep (fun _ => (highBit:ℤ)) flags := rep_const _
  have hp : digits (fun i => f i + (highBit:ℤ) - g i) := by
    intro i hi
    have ha := hf i hi
    have hb := hg i hi
    dsimp only
    have he : (radix:ℤ) = (highBit:ℤ)+(highBit:ℤ) := by decide +kernel
    omega
  have hm := (hx.add hr).sub hy (fun i hi => by
    have ha := hf i hi
    have hb := hg i hi
    omega)
  apply (hm.land hr hp (fun _ _ => by decide +kernel)).congr
  intro i hi
  have h := hp i hi
  dsimp only at h
  rw [Int.toNat_natCast,top_bit (by omega),selectBit]
  split_ifs <;> simp <;> omega

end
end VortexM2.Slate
