import VortexM2.SlateSum

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g h : ℕ → ℤ}

def choose (f g h : ℕ → ℤ) (s n : ℕ) :=
  if n < 25 then f (n+s) else if n < 40 then g (n+s) else h (n+s)

theorem choose_le (hf : small f) (hg : small g) (hh : small h)
    (hs : m ≤ 1) (hn : n < 90) : choose f g h m n ∈ Icc 0 ceiling := by
  unfold choose
  split_ifs
  · exact hf _ (by omega)
  · exact hg _ (by omega)
  exact hh _ (by omega)

theorem join_eq (f g h : ℕ → ℤ) (n : ℕ) :
    crop 0 25 (fun i => f i + f (i+1)) n + crop 25 40 (fun i => g i + g (i+1)) n +
      crop 40 90 (fun i => h i + h (i+1)) n =
    joinEnds (choose f g h 0) (choose f g h 1) n := by
  unfold crop joinEnds choose
  simp only [Nat.add_zero]
  split_ifs <;> omega

theorem sound (hi : i ≤ j) (hj : j ≤ 48) (hc : goodPair i j = true) : Pass i j := by
  obtain ⟨f,h₀,hf,pf⟩ := band_sound (m:=0) (n:=25) i j (Nat.zero_le i) (hi.trans hj)
    (by decide) (by decide)
  obtain ⟨g,h₁,hg,pg⟩ := band_sound (m:=25) (n:=40) i j hi hj (by decide) (by decide)
  obtain ⟨h,h₂,hh,ph⟩ := band_sound (m:=40) (n:=90) i j hj le_rfl (by decide) (by decide)
  have hq := ((h₀.add h₁).add h₂).congr
    (g := joinEnds (choose f g h 0) (choose f g h 1)) (fun n _ => join_eq f g h n)
  have he : (packedTotal i j:ℤ) = ∑ n ∈ Finset.range 90,
      (choose f g h 0 n + choose f g h 1 n) :=
    join_total hq (fun _ hn => choose_le hf hg hh (by decide) hn)
      (fun _ hn => choose_le hf hg hh (by decide) hn)
  refine ⟨choose f g h 0,choose f g h 1,?_,?_⟩
  · rw [← he]
    have hle : packedTotal i j ≤ limit.toNat := of_decide_eq_true hc
    have hl : 0 ≤ limit := by decide +kernel
    omega
  intro n hn k hk hp
  unfold inside at hp
  unfold choose
  split_ifs at hp ⊢
  · exact ⟨pf k (Nat.zero_le _) hp n,pf k (Nat.zero_le _) hp _⟩
  · exact ⟨pg k hp.1 hp.2 n,pg k hp.1 hp.2 _⟩
  exact ⟨ph k hp hk n,ph k hp hk _⟩

end
end VortexM2.Slate
