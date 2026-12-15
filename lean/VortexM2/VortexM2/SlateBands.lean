import VortexM2.SlateWindow

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X Y A B : ℕ}

def small (f : ℕ → ℤ) := ∀ m ≤ 90, f m ∈ Icc 0 ceiling

theorem small.short (hf : small f) : shortWord f := by
  intro m hm
  have h := hf m (by omega)
  exact ⟨h.1,h.2.trans_lt (by decide +kernel)⟩

theorem peak_sound (i j : ℕ) (h : A+n ≤ 48) :
    ∃ f, rep f (peak (entry i j) A n) ∧ small f ∧
      ∀ k, A ≤ k → k ≤ A+n → ∀ m, point i j k m ≤ f m := by
  induction n with
  | zero =>
    have ha : A ≤ 48 := by omega
    refine ⟨point i j A,entry_rep i j ha,fun _ hm => point_mem _ _ ha hm,?_⟩
    intro k hk hu m
    rw [show k = A by omega]
  | succ n ih =>
    obtain ⟨f,hf,hs,hp⟩ := ih (by omega)
    have ha : A+n+1 ≤ 48 := by omega
    have hh : small (point i j (A+n+1)) := fun _ hm => point_mem _ _ ha hm
    refine ⟨fun m => max (f m) (point i j (A+n+1) m),
      vmax_rep hf (entry_rep _ _ ha) hs.short hh.short,?_,?_⟩
    · intro m hm
      exact ⟨(hs m hm).1.trans (le_max_left _ _),max_le (hs m hm).2 (hh m hm).2⟩
    intro k hl hu m
    rcases le_or_gt k (A+n) with he|he
    · exact (hp k hl he m).trans (le_max_left _ _)
    rw [show k = A+n+1 by omega]
    exact le_max_right _ _

def shifted (f : ℕ → ℤ) (m : ℕ) : ℤ := if m < 90 then f (m+1) else 0

theorem shifted_rep (hx : rep f X) (hf : small f) : rep (shifted f) (X/radix) := by
  have ht := (head_tail (n := 90) hf.short.valid hx).2
  rw [rep,ht,show 91=90+1 by rfl,form_truncate 90,show shifted f 90 = 0 by simp [shifted],zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [shifted,if_pos (Finset.mem_range.mp hi)]

theorem adjacent_rep (hx : rep f X) (hf : small f) (hl : A ≤ B) (hu : B ≤ 90) :
    rep (crop A B (fun m => f m + f (m+1))) (adjacentSum X &&& (radix^B-radix^A)) := by
  have hb : digits (fun m => f m + shifted f m) := by
    intro m hm
    have hs := hf m (by omega)
    have hh : shifted f m ∈ Icc 0 ceiling := by
      rw [shifted];split
      · exact hf _ (by omega)
      exact ⟨le_rfl,by decide +kernel⟩
    exact ⟨add_nonneg hs.1 hh.1,(add_le_add hs.2 hh.2).trans_lt (by decide +kernel)⟩
  apply (crop_rep hl (by omega) (hx.add (shifted_rep hx hf)) hb).congr
  intro m _
  rw [crop,crop]
  split
  · rw [shifted,if_pos (show m < 90 by omega)]
  rfl

theorem band_sound (i j : ℕ) (hab : A ≤ B) (hb : B ≤ 48) (hl : m ≤ n) (hu : n ≤ 90) :
    ∃ f, rep (crop m n (fun s => f s + f (s+1))) (band (entry i j) A B m n) ∧ small f ∧
      ∀ k, A ≤ k → k ≤ B → ∀ r, point i j k r ≤ f r := by
  obtain ⟨f,hf,hs,hp⟩ := peak_sound (A := A) (n := B-A) i j (by omega)
  rw [Nat.add_sub_of_le hab] at hp
  exact ⟨f,adjacent_rep hf hs hl hu,hs,hp⟩

end
end VortexM2.Slate
