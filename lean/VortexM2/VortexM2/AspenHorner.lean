import VortexM2.AspenTransform

open Filter Set
namespace VortexM2.Aspen
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def power : ℕ → Block
  | 0 => scalar 1
  | n+1 => scale.times (power n)

theorem power_ok (n : ℕ) : Exact width (power n) (fun x => den x^n) := by
  induction n with
  | zero => exact (scalar_ok _ _).congr (by intro x; simp)
  | succ n ih => exact (scale_ok.times ih).congr (by intro x; rw [pow_succ'])

def read : ℕ → Block → Block → Block → Poly → Block
  | i, acc, _, _, [] => (power (98-i)).times acc
  | i, acc, u, v, a::p =>
    read (i+1) (Block.plus width (scale.times acc) (u.scale a)) v (advance u v) p

def transform (p : Poly) := read 0 (scalar 0) (scalar 1) input p

theorem encode {u v acc : Block} (hu : Exact width u (symbol i))
    (hv : Exact width v (symbol (i+1))) (hs : Exact width acc F) (hl : i+A.length ≤ 98) :
    Exact width (read i acc u v A) (fun x =>
      den x^(98-i)*F x + den x^97*(terms i A).eval (arg x)) := by
  induction A generalizing i u v acc F with
  | nil =>
    rw [read]
    apply ((power_ok _).times hs).congr
    intro x
    simp [terms]
  | cons a p ih =>
    rw [List.length_cons] at hl
    rw [read]
    apply (ih hv (next hu hv) ((scale_ok.times hs).plus (hu.scale _)) (by omega)).congr
    intro x
    rw [symbol,terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      ← chebEval_eq_poly,mul_add,← mul_assoc,← pow_succ,
      show 98-(i+1)+1=98-i by omega,
      show den x^(98-(i+1))*((a:ℝ)*(den x^i*chebEval i (arg x))) =
        (a:ℝ)*(den x^(98-(i+1))*den x^i)*chebEval i (arg x) by ring,
      ← pow_add,show 98-(i+1)+i=97 by omega]
    ring

theorem transformed (hl : A.length ≤ 98) :
    Exact width (transform A) (fun x => den x^97*(terms 0 A).eval (arg x)) := by
  have he : Exact width (scalar 1) (symbol 0) := by
    apply (scalar_ok _ _).congr
    intro x
    simp [symbol,chebEval]
  apply (encode he input_ok (scalar_ok width 0) (by simpa using hl : 0+A.length ≤ 98)).congr
  intro x
  simp

end
end VortexM2.Aspen
