import VortexM2.FineGrid

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

def eleven (x : ℤ) : ℤ :=
  let d := (scale:ℤ)
  1024*x^11 - 2816*x^9*d^2 + 2816*x^7*d^4 - 1232*x^5*d^6 + 220*x^3*d^8 - 11*x*d^10

def dbl (n : ℕ) (v : ℤ) : ℤ := 2 * v^2 - (scale:ℤ)^(2*n)

def poly176 (v : ℕ) : ℤ :=
  dbl 88 (dbl 44 (dbl 22 (dbl 11 (eleven (254 * (v:ℤ) - scale)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem gridCheck : ∀ j : Fin 176, 0 < zi j ∧ 127 * (zi j + 1) < scale ∧
    zi (j.val+1) + 1 < zi j ∧ poly176 (zi j) * poly176 (zi j + 1) < 0 := by
  decide +kernel

end
end VortexM2.Fine
