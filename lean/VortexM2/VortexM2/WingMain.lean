import VortexM2.WingDensity

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

open Primitive (rad)

def principal (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  (m:ℝ)/d^2 * nearPair (mfoldPolarPoint m d (F d)) (polarUnit (s/m)) (rad m (F s))

theorem only_main (hm : 2 ≤ m) (hd : d ≤ 1/2^80) (F : ℝ → ℝ) :
    density m F d = principal m F d := by
  have hl : d ≤ 1/16 := hd.trans (by norm_num)
  funext s
  rw [density,if_pos hl,order,if_pos hd,replacement,principal]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < m)) (by
    intro k _ hn
    rw [part,if_neg hn,polyPair,if_pos rfl])]
  rw [part,if_pos rfl,Orbit.angle,Nat.cast_zero,mul_zero,zero_add]

def fast (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if d ≤ 1/2^80 then principal m F d else density m F d

theorem fast_eq (hm : 2 ≤ m) (F : ℝ → ℝ) (d : ℝ) : fast m F d = density m F d := by
  rw [fast]
  split
  · next hd => exact (only_main hm hd F).symm
  rfl

theorem fast_error (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (q : Grids d) :
    |q.eval (shortDensity m F d)-q.eval (fast m F d)| ≤ logCost := by
  rw [fast_eq hm.1]
  exact error hm hf hd q

end
end VortexM2.Wing
