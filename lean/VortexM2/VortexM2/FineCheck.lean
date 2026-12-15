import VortexM2.FineTable

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

def leg (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (32 - n) * (Nat.choose 32 n : ℤ) * (Nat.choose (32+n) n : ℤ)

def value (x : ℕ) : ℤ :=
  ∑ n ∈ range 33, leg n * (x : ℤ) ^ n * (scale : ℤ) ^ (32 - n)

def coarse (i : Fin 32) : ℕ := gauss32DyadicNumerators.getD i.val 0

def moment (k : ℕ) : ℕ := ∑ i : Fin 32, wi i * xi i ^ k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rootCheck (i : Fin 32) :
    coarse i * 2^256 ≤ xi i ∧ xi i + 1 ≤ (coarse i + 1) * 2^256 ∧
    wi i ≤ scale ∧ value (xi i) * value (xi i + 1) < 0 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem momentCheck (k : Fin 32) :
    (k.val + 1) * moment k ≤ scale ^ (k.val + 1) ∧
    scale ^ (k.val + 1) ≤ (k.val + 1) * (moment k + 64 * scale ^ k.val) := by
  fin_cases k <;> decide +kernel

end
end VortexM2.Fine
