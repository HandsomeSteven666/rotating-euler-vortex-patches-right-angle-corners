import VortexM2.BudTree

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {v w : ℕ → ℝ}

theorem perturb (he : 0 ≤ e) (hv : ∀ j < n, |v j| ≤ 2) (hw : ∀ j < n, |w j| ≤ 2)
    (hc : ∀ j < n, |v j-w j| ≤ e) (p : Poly) :
    |series v n p-series w n p| ≤ n*e*2^n*(weight n p:ℝ) := by
  induction n generalizing p with
  | zero => simp [series]
  | succ n ih =>
    have hv' := fun j (h : j < n) => hv j (by omega)
    have hw' := fun j (h : j < n) => hw j (by omega)
    have hh := ih hv' hw' fun j h => hc j (by omega)
    have h₁ := mul_le_mul (hv n (by omega)) (hh (right n p)) (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (hc n (by omega)) (size hw' (right n p)) (abs_nonneg _) he
    have h₃ := mul_nonneg he ((abs_nonneg _).trans (size hw' (left n p)))
    have h₄ := mul_nonneg he ((abs_nonneg _).trans (size hw' (right n p)))
    rw [series,series,add_sub_add_comm,show v n*series v n (right n p)-w n*series w n (right n p) =
      v n*(series v n (right n p)-series w n (right n p))+(v n-w n)*series w n (right n p)
      by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hh _) (abs_add_le _ _)).trans ?_)
    rw [abs_mul,abs_mul,weight,Int.cast_add,Nat.cast_succ,pow_succ]
    linarith only [h₁,h₂,h₃,h₄,(abs_nonneg _).trans (hh (left n p))]

theorem original (p : Poly) (i : ℕ) (x : ℝ) :
    (terms i p).eval (2*x-1) =
      (Density.scale:ℝ)*QPoly.eval (QPoly.weightedCheb i (Density.decode p)) x := by
  induction p generalizing i with
  | nil => simp [terms,Density.decode,QPoly.weightedCheb,QPoly.eval]
  | cons a p ih =>
    rw [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,← chebEval_eq_poly,
      ih,show Density.decode (a::p) = (a:ℚ)/(Density.scale:ℚ)::Density.decode p from rfl,
      QPoly.weightedCheb,QPoly.eval_add,QPoly.eval_scale,QPoly.eval_cheb,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_intCast]
    have hp : (Density.scale:ℝ) ≠ 0 := by norm_num [Density.scale]
    field_simp
    ring

theorem source_eq (p : Poly) (x : ℝ) :
    (terms 0 p).eval (2*x-1) = (10:ℝ)^31*Hol.source p x := by
  rw [original,QPoly.eval_weightedCheb,Hol.source,centerPolynomial,Density.scale]
  norm_num

end
end VortexM2.Bud
