import VortexM2.SlateBands

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X : ℕ}

theorem form_mod (n : ℕ) (f : ℕ → ℤ) :
    form n f ≡ (∑ i ∈ Finset.range n, f i) [ZMOD (radix:ℤ)-1] := by
  have h : (radix:ℤ) ≡ 1 [ZMOD (radix:ℤ)-1] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr dvd_rfl)
  induction n with
  | zero => simp [form]
  | succ n ih =>
    rw [form_truncate,Finset.sum_range_succ]
    exact ih.add (by simpa using (h.pow n).mul_left (f n))

theorem decode (hx : rep f X) (hf : ∀ i < 91, f i ∈ Icc 0 (ceiling+ceiling)) :
    ((X%(radix-1):ℕ):ℤ) = ∑ i ∈ Finset.range 91, f i := by
  have hl : 0 ≤ ∑ i ∈ Finset.range 91, f i :=
    Finset.sum_nonneg (fun i hi => (hf i (Finset.mem_range.mp hi)).1)
  have hu : (∑ i ∈ Finset.range 91, f i) < (radix:ℤ)-1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => (hf i (Finset.mem_range.mp hi)).2))
    rw [Finset.sum_const,Finset.card_range]
    decide +kernel
  have he := form_mod 91 f
  rw [← Int.ofNat_mod_ofNat,Nat.cast_sub width_gt.le,Nat.cast_one,hx]
  exact Eq.trans he (Int.emod_eq_of_lt hl hu)

def joinEnds (f g : ℕ → ℤ) (m : ℕ) := if m < 90 then f m + g m else 0

theorem join_total (h : rep (joinEnds f g) X)
    (hf : ∀ i < 90, f i ∈ Icc 0 ceiling) (hg : ∀ i < 90, g i ∈ Icc 0 ceiling) :
    ((X%(radix-1):ℕ):ℤ) = ∑ i ∈ Finset.range 90, (f i + g i) := by
  have hh (i : ℕ) (_ : i < 91) : joinEnds f g i ∈ Icc 0 (ceiling+ceiling) := by
    unfold joinEnds
    split
    · rename_i hi
      exact ⟨add_nonneg (hf i hi).1 (hg i hi).1,add_le_add (hf i hi).2 (hg i hi).2⟩
    exact ⟨le_rfl,by decide +kernel⟩
  rw [decode h hh,Finset.sum_range_succ (n:=90),show joinEnds f g 90 = 0 by simp [joinEnds],add_zero]
  exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))

end
end VortexM2.Slate
