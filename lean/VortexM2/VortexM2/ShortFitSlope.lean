import VortexM2.ShortFitExact

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

open Density (mass mass_pos)

noncomputable def size (p : List ℤ) := (mass p:ℝ)/2^96

theorem nonneg (p : List ℤ) : 0 ≤ size p :=
  div_nonneg (Int.cast_nonneg.mpr (mass_pos p)) (by positivity)

theorem size_cons (a : ℤ) (p : List ℤ) :
    size (a::p) = |(a:ℝ)/2^96| + size p := by
  rw [size,size,mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs,add_div,
    abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^96)]

theorem tail_size (a : ℤ) (p : List ℤ) : size p ≤ size (a::p) := by
  rw [size_cons]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem value_le (hx : |x| ≤ 1) (p : List ℤ) : |value p x| ≤ size p := by
  induction p with
  | nil => simp [value,size,mass]
  | cons a p ih =>
    rw [value,size_cons]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

theorem lipschitz (hx : |x| ≤ 1) (hy : |y| ≤ 1) (p : List ℤ) :
    |value p x-value p y| ≤ p.length * size p * |x-y| := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rw [value,value,add_sub_add_left_eq_sub,show x*value p x-y*value p y =
      x*(value p x-value p y) + (x-y)*value p y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih
    have h₂ := mul_le_mul_of_nonneg_left (value_le hy p) (abs_nonneg (x-y))
    refine (add_le_add h₁ h₂).trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_trans (le_of_eq (show _ = ((p.length:ℝ)+1)*size p*|x-y| by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_size a p)
        (by positivity)) (abs_nonneg _))

end
end VortexM2.ShortFit
