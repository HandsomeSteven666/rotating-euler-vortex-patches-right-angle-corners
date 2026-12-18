import VortexM2.OrchidEngine

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {p₁ p₂ : Pair} {f g : ℝ → ℂ}

def represents (p : Pair) (a : ℝ) (f : ℝ → ℂ) : Prop :=
  Exact stride p.re (fun x => a*(f x).re) ∧ Exact stride p.im (fun x => a*(f x).im)

theorem product_ok (hh : represents p₁ a f) (he : represents p₂ b g) :
    represents (product p₁ p₂) (a*b) (fun x => f x*g x) := by
  constructor
  · apply ((hh.1.times he.1).plus ((hh.2.times he.2).scale (-1))).congr
    intro x
    rw [Complex.mul_re]
    push_cast
    ring
  · apply ((hh.1.times he.2).plus (hh.2.times he.1)).congr
    intro x
    rw [Complex.mul_im]
    ring

def rotation (q : Bank) (x : ℝ) : ℂ := ⟨image q.re x/24,-image q.im x/24⟩
def modes (q : Bank) (x : ℝ) (n : ℕ) := image (q.modes.getD n 0) x

theorem column_ok (w : ℕ) : Exact stride (column w) (fun x => (U0:ℝ)*image w x) := by
  have hh : (row w).length ≤ 76+1 := Frond.length _ _
  apply (Frond.exact_cheb stride hh).congr
  intro x
  rw [Calyx.image,U0]
  push_cast
  ring

theorem axis_ok (q : Bank) : represents (axis q) B0 (rotation q) := by
  constructor
  · apply (column_ok _).congr
    intro x
    rw [rotation,B0]
    push_cast
    ring
  · apply ((column_ok _).scale (-1)).congr
    intro x
    rw [rotation,B0]
    push_cast
    ring

theorem power_ok (q : Bank) (n : ℕ) :
    represents (mulPower q n) ((B0:ℝ)^(n+2)) (fun x => (rotation q x)^(n+2)) := by
  induction n with
  | zero =>
    simp only [zero_add,sq,mulPower]
    exact product_ok (axis_ok q) (axis_ok q)
  | succ n ih =>
    rw [mulPower,show n+1+2 = n+2+1 by omega,pow_succ]
    simp only [pow_succ (rotation q _ : ℂ) (n+2)]
    exact product_ok ih (axis_ok q)

theorem real_power (q : Bank) (n : ℕ) :
    Exact stride (mulPower q n).re (fun x => (B0:ℝ)^(n+2)*Pollen.power (rotation q x) n) :=
  (power_ok q n).1

theorem factor (hn : n < 10) :
    ((common/((n+1:ℤ)*(n+2:ℤ)) : ℤ):ℝ) = (common:ℝ)/((n+1:ℝ)*(n+2:ℝ)) ∧
    ((common/((n+1:ℤ)*(n+3:ℤ)) : ℤ):ℝ) = (common:ℝ)/((n+1:ℝ)*(n+3:ℝ)) := by
  interval_cases n <;> norm_num [common]

end
end VortexM2.Orchid
