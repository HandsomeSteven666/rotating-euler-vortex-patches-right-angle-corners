import VortexM2.ArcPower
import VortexM2.WallPoly
import VortexM2.InitialProfileIncreasing
import VortexM2.Center34

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

open Wall

theorem power_eq (a : List ℤ) (k : ℕ) (p q : Poly) (x : ℝ)
    (hp : val p x = chebEval k (2*x-1))
    (hq : val q x = chebEval (k+1) (2*x-1)) :
    val (power a p q) x = 10^28 * QPoly.eval (QPoly.weightedCheb k (decode a)) x := by
  induction a generalizing k p q with
  | nil => simp [power,val,decode,QPoly.weightedCheb,QPoly.eval]
  | cons n a ih =>
    have hh : val (advance p q) x = chebEval (k+1+1) (2*x-1) := by
      rw [advance,sum_val,sum_val,val,mul_val,mul_val,mul_val,hp,hq,chebEval]
      push_cast
      ring
    rw [power,sum_val,mul_val,ih (k+1) q _ hq hh,hp]
    rw [show decode (n::a) = ((n:ℚ)/10^28)::decode a from rfl,
      QPoly.weightedCheb,QPoly.eval_add,QPoly.eval_scale,QPoly.eval_cheb]
    push_cast
    ring

theorem factor_eq (p : List ℤ) (z : ℝ) :
    P (factor p) z = 1-z*centerPolynomial (decode p) z := by
  have he := power_eq p 0 [1] [-1,2] z (by simp [val,chebEval]) (by simp [val,chebEval];ring)
  rw [QPoly.eval_weightedCheb] at he
  simp only [Nat.zero_add] at he
  rw [P,factor,sum_val,val,val,val,mul_val,he]
  unfold centerPolynomial unit
  push_cast
  ring

theorem slope_eq (p : List ℤ) (z : ℝ) :
    P (slopePoly (factor p)) z = monoExpr (decode p) z := by
  obtain ⟨v,hv,he⟩ := Wall.slope (factor p) z
  have hf : P (factor p) = fun x => 1 - x*centerPolynomial (decode p) x :=
    funext (factor_eq p)
  rw [hf] at hv
  have hh := ((hasDerivAt_id' z).mul (centerPolynomial_hasDerivAt (decode p) z)).const_sub 1
  rw [monoExpr_eq,he,factor_eq,hv.unique hh,(centerPolynomial_hasDerivAt _ _).deriv]
  ring
end
end VortexM2.Arc
