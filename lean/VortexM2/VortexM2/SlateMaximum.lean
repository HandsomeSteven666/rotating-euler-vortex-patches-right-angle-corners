import VortexM2.SlateMark

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

variable {f g : ℕ → ℤ} {X Y : ℕ}

def maskOf (x : ℕ) := x - (x >>> 83)

theorem mask_rep {v : ℕ → ℤ} (h : rep (fun i => (highBit:ℤ)*v i) X)
    (hp : ∀ i < 91, 0 ≤ v i) :
    rep (fun i => ((highBit:ℤ)-1)*v i) (maskOf X) := by
  rw [rep,form_mul] at h
  have hh : X = highBit*(form 91 v).toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg (form_nn hp),h]
  have he : X >>> 83 = (form 91 v).toNat := by
    rw [Nat.shiftRight_eq_div_pow,hh]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < highBit)
  have hs : X >>> 83 ≤ X := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  rw [rep,maskOf,Nat.cast_sub hs,he,Int.toNat_of_nonneg (form_nn hp),h,form_mul]
  ring

theorem select_rep (hx : rep f X) (hf : shortWord f)
    {v : ℕ → ℤ} (hv : ∀ i < 91, v i = 0 ∨ v i = 1)
    (hy : rep (fun i => ((highBit:ℤ)-1)*v i) Y) :
    rep (fun i => f i * v i) (X &&& Y) := by
  have hb : digits (fun i => ((highBit:ℤ)-1)*v i) := by
    intro i hi
    dsimp only
    rcases hv i hi with h|h <;> rw [h] <;> decide +kernel
  apply (hx.land hy hf.valid hb).congr
  intro i hi
  have ha := hf i hi
  rcases hv i hi with h|h
  · simp [h]
  rw [h,mul_one,mul_one,show ((highBit:ℤ)-1).toNat = 2^83-1 by decide +kernel]
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow
    (show (f i).toNat < 2^83 by change (f i).toNat < highBit;omega),Int.toNat_of_nonneg ha.1]

theorem vmax_rep (hx : rep f X) (hy : rep g Y) (hf : shortWord f) (hg : shortWord g) :
    rep (fun i => max (f i) (g i)) (vmax X Y) := by
  have hv (i : ℕ) (_ : i < 91) : selectBit f g i = 0 ∨ selectBit f g i = 1 := by
    unfold selectBit;split <;> simp
  have hm := mask_rep (mark_rep hx hy hf hg) (fun i hi => by rcases hv i hi with h|h <;> simp [h])
  have ha := select_rep hx hf hv hm
  have hb := select_rep hy hg hv hm
  have hs : ∀ i < 91, g i * selectBit f g i ≤ g i + f i * selectBit f g i := by
    intro i hi
    rcases hv i hi with he|he
    · simpa [he] using (hg i hi).1
    simp [he,(hf i hi).1]
  apply ((hy.add ha).sub hb hs).congr
  intro i _
  unfold selectBit
  split
  · rename_i h
    rw [max_eq_left h];ring
  rename_i h
  simp [max_eq_right (le_of_not_ge h)]

end
end VortexM2.Slate
