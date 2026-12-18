import VortexM2.BudError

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

def basis (j : ℕ) (x : ℝ) := chebEval (2^j) x
def power (j : ℕ) := Frond.cheb field (2^j) (List.replicate (2^j) 0 ++ [1])

theorem term_one (d i : ℕ) (x : ℝ) :
    (terms i (List.replicate d 0 ++ [1])).eval x = chebEval (i+d) x := by
  induction d generalizing i with
  | zero => simp [terms,chebEval_eq_poly]
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,terms,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Int.cast_zero,zero_mul,zero_add,ih,show i+1+d = i+(d+1) by omega]

theorem power_ok (j : ℕ) : Exact field (power j) (fun x => (↑(2:ℤ):ℝ)*basis j x) := by
  unfold power
  apply (Frond.exact_cheb _ (by simp)).congr
  intro x
  simp [term_one,basis]

theorem basis_bound (j : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) : |basis j x| ≤ 1 :=
  chebEval_abs_le_one _ hx.1 hx.2

theorem step (j : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    basis (j+1) x = 2*basis j x^2-1 := by
  have he := Real.cos_arccos hx.1 hx.2
  unfold basis
  rw [← he,chebEval_cos,chebEval_cos,pow_succ']
  push_cast
  rw [mul_assoc,Real.cos_two_mul]

def identity (a p : Poly) :=
  decide (a.length ≤ 128) && decide (weight 7 p ≤ 4*10^31) &&
    Block.test field 0 0 (Block.plus field (folded field 2 power 7 p)
      ((Frond.cheb field 127 a).scale (-64)))

theorem identify {p : Poly} (h : identity A p = true) (hx : x ∈ Icc (0:ℝ) 1) :
    series (fun j => basis j (2*x-1)) 7 p = (10:ℝ)^31*Hol.source A x := by
  simp only [identity,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : 2*x-1 ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hx.1,hx.2]
  have ha := ((folded_ok power_ok 7 p).plus
    ((Frond.exact_cheb field (D:=127) h.1.1).scale (-64))).bound h.2 hh
  rw [source_eq,abs_le] at ha
  push_cast at ha
  linarith only [ha.1,ha.2]

end
end VortexM2.Bud
