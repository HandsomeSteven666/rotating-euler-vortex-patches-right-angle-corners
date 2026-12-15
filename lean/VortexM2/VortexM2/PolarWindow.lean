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

def group (c e : List ℕ) (j : ℕ) (b : Block) (start n : ℕ) :=
  ∑ k ∈ Finset.range n, panel c e j b (start+k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem far_end :
    group FastQ.c3 FastQ.edges3 16 .far 53 4 = -663909773381518491070795990468345161520925892083343363313286279982113632211129110804551799337499581049268389958357183951550833177673394536253385059289869171628150802135897941166242097175425417939659490298402373568040078490242320727630028635897076660436613238259978215363491294792290660119068650094453501389560948547451069004962168870540660128127195346178486304410299598097418743768558681352400262866232152324019971041390258652550032633691635712 := by decide +kernel

end
end VortexM2.Polar
