import VortexM2.SlateForm

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X Y : ℕ}

theorem bounded.tail (h : bounded (n+1) f) : bounded n (fun i => f (i+1)) :=
  fun i hi => h (i+1) (by omega)

theorem head_tail {X : ℕ} (h : bounded (n+1) f)
    (he : (X:ℤ) = form (n+1) f) :
    X % radix = (f 0).toNat ∧ ((X/radix:ℕ):ℤ) = form n (fun i => f (i+1)) := by
  have h₀ := h 0 (by omega)
  have hi := form_nn (f := fun i => f (i+1)) (n := n) (fun i hi => (h.tail i hi).1)
  have hf : (f 0).toNat < radix := by omega
  have hx : X = (f 0).toNat + radix*(form n (fun i => f (i+1))).toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hi,Int.toNat_of_nonneg h₀.1,he,form_head]
  rw [hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf,Nat.add_mul_div_left _ _ width_pos,
    Nat.div_eq_of_lt hf,zero_add,Int.toNat_of_nonneg hi]
  exact ⟨rfl,rfl⟩

theorem land_form (hf : bounded n f) (hg : bounded n g)
    (hx : (X:ℤ) = form n f) (hy : (Y:ℤ) = form n g) :
    ((X &&& Y:ℕ):ℤ) = form n (fun i => ((f i).toNat &&& (g i).toNat:ℕ)) := by
  induction n generalizing f g X Y with
  | zero =>
    simp [form] at hx hy
    simp [hx,form]
  | succ n ih =>
    obtain ⟨hx₁,hx₂⟩ := head_tail hf hx
    obtain ⟨hy₁,hy₂⟩ := head_tail hg hy
    have hi := ih hf.tail hg.tail hx₂ hy₂
    have h₀ : (X &&& Y)%radix = (f 0).toNat &&& (g 0).toNat := by
      rw [← hx₁,← hy₁]
      exact Nat.and_mod_two_pow
    have h₁ : (X &&& Y)/radix = X/radix &&& Y/radix := Nat.and_div_two_pow
    have he := Nat.mod_add_div (X &&& Y) radix
    rw [h₀,h₁] at he
    rw [← he,Nat.cast_add,Nat.cast_mul,hi,form_head]

theorem rep.land (hx : rep f X) (hy : rep g Y) (hf : digits f) (hg : digits g) :
    rep (fun i => ((f i).toNat &&& (g i).toNat:ℕ)) (X &&& Y) :=
  land_form hf hg hx hy

theorem rep.congr (hx : rep f X) (he : ∀ i < 91, f i = g i) : rep g X :=
  hx.trans (Finset.sum_congr rfl (fun i hi => by rw [he i (Finset.mem_range.mp hi)]))

theorem rep.add (hx : rep f X) (hy : rep g Y) :
    rep (fun i => f i + g i) (X + Y) := by
  rw [rep,Nat.cast_add,hx,hy,form_add]

theorem rep.sub (hx : rep f X) (hy : rep g Y) (h : ∀ i < 91, g i ≤ f i) :
    rep (fun i => f i - g i) (X - Y) := by
  have hle := form_nn (f := fun i => f i - g i) (n := 91)
    (fun i hi => sub_nonneg.mpr (h i hi))
  rw [form_sub,← hx,← hy] at hle
  rw [rep,Nat.cast_sub (by omega : Y ≤ X),hx,hy,form_sub]

end
end VortexM2.Slate
