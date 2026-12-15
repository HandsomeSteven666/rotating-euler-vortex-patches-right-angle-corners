import VortexM2.PolarWeight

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

def tile (c e : List ℕ) (j r : ℕ) : ℤ :=
  if r < 47 then panel c e j .small r else
  if r < 94 then panel c e j .left (r-47) else
  if r < 142 then panel c e j .right (r-94) else
  if r < 144 then panel c e j .middle (r-142) else
  panel c e j .far (r-144)

def triple (c e : List ℕ) (j t : ℕ) : ℤ :=
  tile c e j (3*t) + tile c e j (3*t+1) + tile c e j (3*t+2)

theorem tiled (c e : List ℕ) (j : ℕ) :
    ∑ r ∈ Finset.range 201, tile c e j r = total c e j := by
  rw [show 201 = 144+57 by decide,Finset.sum_range_add,
      show 144 = 142+2 by decide,Finset.sum_range_add,
      show 142 = 94+48 by decide,Finset.sum_range_add,
      show 94 = 47+47 by decide,Finset.sum_range_add,total,← add_assoc (sum c e j .small + sum c e j .left)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· + ·) ?_ ?_
      · refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl
          intro r hr
          rw [tile,if_pos (Finset.mem_range.mp hr)]
        · apply Finset.sum_congr rfl
          intro r hr
          have : r < 47 := Finset.mem_range.mp hr
          rw [tile,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
      · apply Finset.sum_congr rfl
        intro r hr
        have : r < 48 := Finset.mem_range.mp hr
        rw [tile,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        apply congrArg (panel c e j _)
        omega
    · apply Finset.sum_congr rfl
      intro r hr
      have : r < 2 := Finset.mem_range.mp hr
      rw [tile,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      apply congrArg (panel c e j _)
      omega
  · apply Finset.sum_congr rfl
    intro r _
    rw [tile,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    apply congrArg (panel c e j _)
    omega

theorem triples (c e : List ℕ) (j : ℕ) :
    ∑ t ∈ Finset.range 67, triple c e j t = total c e j := by
  have hh (n : ℕ) : ∑ t ∈ Finset.range n, triple c e j t =
      ∑ r ∈ Finset.range (3*n), tile c e j r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add,triple]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero]
  exact (hh 67).trans (tiled c e j)

end
end VortexM2.Polar
