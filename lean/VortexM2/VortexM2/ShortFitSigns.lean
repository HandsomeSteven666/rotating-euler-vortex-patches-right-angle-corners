import VortexM2.ShortFitData

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

def scale : ℕ := 2^96

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

def seven (x : ℤ) : ℤ :=
  let d := (scale:ℤ)
  64*x^7-112*x^5*d^2+56*x^3*d^4-7*x*d^6

def dbl (n : ℕ) (v : ℤ) : ℤ := 2*v^2-(scale:ℤ)^(2*n)

def poly112 (v : ℕ) : ℤ :=
  dbl 56 (dbl 28 (dbl 14 (dbl 7 (seven ((v:ℤ)-scale)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gridCheck : ∀ j : Fin 112, 0 < zi j ∧ zi j + 1 < 2*scale ∧
    zi (j.val+1) + 1 < zi j ∧ poly112 (zi j) * poly112 (zi j+1) < 0 := by
  decide +kernel

end
end VortexM2.ShortFit
