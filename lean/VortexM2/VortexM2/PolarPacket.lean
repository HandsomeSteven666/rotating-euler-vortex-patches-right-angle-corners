import VortexM2.PolarTiles
import VortexM2.PolarBound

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

def stride : ℤ := 2^1384
def digit (ds : List ℕ) (t : ℕ) : ℤ :=
  ((((ds.getD (t/16) 0) >>> (128*(t%16))) % 2^128:ℕ):ℤ) - 2^127

def matchesAt (c e : List ℕ) (j : ℕ) (ds : List ℕ) (t : ℕ) : Prop :=
  |triple c e j t - digit ds t * stride| ≤ stride

instance (c e : List ℕ) (j : ℕ) (ds : List ℕ) (t : ℕ) :
    Decidable (matchesAt c e j ds t) := by unfold matchesAt; infer_instance

def centerSum (ds : List ℕ) := ∑ t ∈ Finset.range 67, digit ds t

def margin (e : List ℕ) (j : ℕ) (ds : List ℕ) (d : ℕ) :=
  (|centerSum ds + FastQ.edge e j| + 67) * (d:ℤ) ≤ 67*24*2^96

instance (e : List ℕ) (j : ℕ) (ds : List ℕ) (d : ℕ) :
    Decidable (margin e j ds d) := by unfold margin; infer_instance

theorem error_sum {ds : List ℕ} (ht : ∀ t : Fin 67, matchesAt c e j ds t) :
    |total c e j - centerSum ds * stride| ≤ 67 * stride := by
  rw [← triples, centerSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he := Finset.sum_le_sum (s:=Finset.range 67)
    (f:=fun t => |triple c e j t - digit ds t * stride|) (g:=fun _ => stride)
    (fun t h => ht ⟨t,Finset.mem_range.mp h⟩)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] using he

end
end VortexM2.Polar
