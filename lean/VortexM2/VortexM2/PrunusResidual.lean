import VortexM2.PrunusInputs

open Filter Set
namespace VortexM2.Prunus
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

open Frond (Pair Represents)
open Petal (sub bounded mul sub_ok mul_ok)
open Ilex (add add_ok number number_ok int_ok)
open Bud (scalar scalar_ok)
open Cassis (Vector)
open Polynomial (derivative)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Ulmus (D₃)
variable {q : Pair} {v : ℕ → Pair} {A₁ : ℝ → ℂ} {B₁ : ℝ → ℕ → ℂ}

def factor (a : ℂ) (n : ℕ) := if n = 0 then 2*a+1 else a+2
def before (b : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else b (n-1)

theorem coef_ok (a₀ : Represents q (2^121) A₁) (n : ℕ) :
    Represents (coef q n) (2^121) (fun x => factor (A₁ x) n) := by
  by_cases hn : n = 0
  · simp only [coef,factor,if_pos hn]
    simpa only [Int.cast_ofNat] using add_ok (int_ok a₀ 2) unit_ok
  simp only [coef,factor,if_neg hn]
  simpa only [Int.cast_ofNat,mul_one] using add_ok a₀ (int_ok unit_ok 2)

theorem prev_ok (b₀ : ∀ n, Represents (v n) (2^105) (fun x => B₁ x n)) (n : ℕ) :
    Represents (prev v n) (2^105) (fun x => before (B₁ x) n) := by
  by_cases hn : n = 0
  · simp only [prev,before,if_pos hn]
    exact null_ok
  simp only [prev,before,if_neg hn]
  exact b₀ _

def expr (a : ℂ) (b : ℕ → ℂ) (n : ℕ) :=
  D₃ a*b (n+1)+(factor a n*b n+before b n)

theorem three_ok (a₀ : Represents q (2^121) A₁)
    (b₀ : ∀ n, Represents (v n) (2^105) (fun x => B₁ x n)) (n : ℕ) :
    Represents (threeCode q v n) (2^347) (fun x => expr (A₁ x) (B₁ x) n) := by
  have h := raise_ok (add_ok ((coef_ok a₀ n).times (b₀ n))
    (raise_ok (prev_ok (B₁:=B₁) b₀ n) 121)) 121
  rw [← mul_assoc] at h
  rw [show (2:ℝ)^347 = 2^121*2^121*2^105 by norm_num]
  exact add_ok ((denom_ok a₀).times (b₀ _)) h

set_option exponentiation.threshold 2048
theorem small_ok (h : Represents q (2^226) f) (hc : small q = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : ‖f x‖ ≤ 1/2^66 := by
  have hh := Petal.packed h (by positivity) hc hx
  push_cast at hh
  linarith only [hh]

theorem large_ok (h : Represents q (2^347) f) (hc : large q = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : ‖f x‖ ≤ 1/2^66 := by
  have hh := Petal.packed h (by positivity) hc hx
  push_cast at hh
  linarith only [hh]

structure Residual (m : ℕ) (z : ℂ) (b : ℕ → ℂ) : Prop where
  first : ‖z*b 0-target m z‖ ≤ 1/2^66
  two : m = 2 → ∀ n < 5, ‖(z+1)*b (n+1)+b n‖ ≤ 1/2^66
  three : m = 3 → ∀ n < 5, ‖expr z b n‖ ≤ 1/2^66

theorem residual (hm : m ∈ Icc 2 3) (p : Bool) (hx : x ∈ Icc (-1:ℝ) 1) :
    Residual m (valueA m p x) (valueB m p x) := by
  have hh := passed hm p
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hh
  have hv := start_ok (B₁:=valueB m p) m (axis_ok m p) (b_ok m p)
  have hi := small_ok hv hh.1 hx
  refine ⟨hi,?_,?_⟩
  · intro h n hn
    have ht := hh.2 n hn
    rw [step,if_pos h] at ht
    have h₂ := small_ok (two_ok (B₁:=valueB m p) (axis_ok m p) (b_ok m p) n) ht hx
    exact h₂
  intro h n hn
  have ht := hh.2 n hn
  rw [step,if_neg (show m ≠ 2 by omega)] at ht
  have h₃ := large_ok (three_ok (B₁:=valueB m p) (axis_ok m p) (b_ok m p) n) ht hx
  exact h₃

end
end VortexM2.Prunus
