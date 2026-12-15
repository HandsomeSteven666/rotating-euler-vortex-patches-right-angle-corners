import VortexM2.PolarColumn

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

def denom : ℕ := grid * full
def back (n : ℤ) : ℝ := (n:ℝ) / denom

theorem denom_pos : (0:ℝ) < denom := by
  rw [denom,Nat.cast_mul]
  exact mul_pos grid_pos full_pos

theorem piece_real (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :
    back (piece c e j b k i) =
      Fine.weight i * (LogFit.step b k * decode (column c e j b k i)) := by
  rw [back,piece,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,width_real,denom,
    Nat.cast_mul,grid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Fine.weight,decode]
  have hs := scale_pos
  have hf := full_pos
  field_simp
  ring

theorem piece_error (h : Near c e j b₀ k i) (hk : k < count b₀) :
    |FastQ.piece c e j b₀ k i - back (piece c e j b₀ k i)| ≤ 1/2^86 := by
  rw [FastQ.piece, piece_real,← mul_sub,← mul_sub,abs_mul,abs_mul]
  have hp := mul_le_mul (PlaneFit.step_abs hk) (column_error h) (abs_nonneg _) (by positivity)
  exact (mul_le_mul (Fine.unit_abs (Fine.weight_mem i)) hp (by positivity) zero_le_one).trans
    (by norm_num)

def panel (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) : ℤ :=
  ∑ i : Fin 32, piece c e j b k i

def sum (c e : List ℕ) (j : ℕ) (b : Block) :=
  ∑ k ∈ Finset.range (count b), panel c e j b k

def total (c e : List ℕ) (j : ℕ) :=
  (sum c e j .small + sum c e j .left) + (sum c e j .right + sum c e j .middle) +
    sum c e j .far

theorem back_sum (c e : List ℕ) (j : ℕ) (b : Block) :
    back (sum c e j b) = LogFit.area (fun b k i => back (piece c e j b k i)) b := by
  unfold back sum panel LogFit.area
  simp only [Int.cast_sum,Finset.sum_div]

theorem back_total (c e : List ℕ) (j : ℕ) :
    back (total c e j) = LogFit.total (fun b k i => back (piece c e j b k i)) := by
  have h (x y : ℤ) : back (x+y) = back x + back y := by
    rw [back,back,back,Int.cast_add,add_div]
  simp only [total,LogFit.total,h,back_sum]

end
end VortexM2.Polar
