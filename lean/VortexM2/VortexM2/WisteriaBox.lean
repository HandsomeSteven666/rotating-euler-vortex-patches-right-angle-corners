import VortexM2.LaburnumComplete

open Filter Set
namespace VortexM2.Wisteria
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog (Small ratio series piece)
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

open Density (mass)
def upper (p : Poly) := p.headD 0 + mass p.tail

def check (m i : ℕ) :=
  let p := Petal.entries (Petal.re m i)
  let q := Petal.entries (Petal.im m i)
  decide (3*mass p ≤ 5*2^120 ∧ 20*mass q ≤ 21*2^120 ∧
    100*(2*upper p+upper q) ≤ -247*2^120)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem checked (hm : m ∈ Icc 2 3) (hi : i ∈ Icc 3 6) : check m i = true := by
  obtain ⟨_,_⟩ := hm
  obtain ⟨_,_⟩ := hi
  interval_cases m <;> interval_cases i <;> decide +kernel

theorem up (p : Poly) (hx : x ∈ Icc (-1:ℝ) 1) :
    (terms 0 p).eval x ≤ (upper p:ℝ) := by
  cases p with
  | nil => simp [upper,terms,mass]
  | cons a p =>
    simp only [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Nat.cast_zero,Polynomial.Chebyshev.T_zero,Polynomial.eval_one,mul_one,upper,List.headD_cons,
      List.tail_cons,Int.cast_add]
    exact add_le_add le_rfl ((le_abs_self _).trans (Sepal.bound p 1 hx))

theorem bounds (hm : m ∈ Icc 2 3) (hi : i ∈ Icc 3 6)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    let z := Petal.vector m i t
    |z.re| ≤ 5/3 ∧ |z.im| ≤ 21/20 ∧ 2*z.re+z.im ≤ -247/100 := by
  have hh := checked hm hi
  simp only [check,decide_eq_true_eq] at hh
  let p := Petal.entries (Petal.re m i)
  let q := Petal.entries (Petal.im m i)
  have h₁ : 3*(mass p:ℝ) ≤ 5*2^120 := by exact_mod_cast hh.1
  have h₂ : 20*(mass q:ℝ) ≤ 21*2^120 := by exact_mod_cast hh.2.1
  have h₃ : 100*(2*(upper p:ℝ)+(upper q:ℝ)) ≤ -247*2^120 := by exact_mod_cast hh.2.2
  have hx := Frond.position_mem ht
  change |(terms 0 p).eval (position i t)/2^120| ≤ _ ∧ |(terms 0 q).eval (position i t)/2^120| ≤ _ ∧
    2*((terms 0 p).eval (position i t)/2^120)+(terms 0 q).eval (position i t)/2^120 ≤ _
  rw [abs_div,abs_div,abs_of_pos (show (0:ℝ)<2^120 by positivity)]
  refine ⟨?_,?_,?_⟩
  · linarith only [h₁,Sepal.bound p 0 hx]
  · linarith only [h₂,Sepal.bound q 0 hx]
  linarith only [h₃,up p hx,up q hx]

end
end VortexM2.Wisteria
