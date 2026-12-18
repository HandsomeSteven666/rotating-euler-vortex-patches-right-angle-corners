import VortexM2.SepalPack

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Density (mass)
variable {p₀ : Poly}

theorem bound (p : Poly) (i : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(terms i p).eval x| ≤ (mass p:ℝ) := by
  induction p generalizing i with
  | nil => simp [terms,mass]
  | cons a p ih =>
    rw [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,← chebEval_eq_poly,
      mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one i hx.1 hx.2)

theorem positive (hh : mass p₀.tail ≤ p₀.headD 0) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ (terms 0 p₀).eval x := by
  cases p₀ with
  | nil => simp [terms]
  | cons a p =>
    have he : (mass p:ℝ) ≤ a := by exact_mod_cast (show mass p ≤ a from hh)
    have ht := (abs_le.mp (bound p 1 hx)).1
    simp only [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_zero,
      Polynomial.Chebyshev.T_zero,Polynomial.eval_one,mul_one]
    linarith only [he,ht]

theorem range (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    value i t ∈ Icc (0:ℝ) 2 := by
  have hv := verified hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hm : (mass (lift (word i)):ℝ) ≤ 2*2^120 := by
    exact_mod_cast (show mass (lift (word i)) ≤ 2*2^120 from hv.1.1.2)
  have hx := Frond.position_mem ht
  rw [value,evaluated,poly]
  exact ⟨div_nonneg (positive hv.1.1.1 hx) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ) < 2^120)).mpr
      ((le_abs_self _).trans ((bound _ _ hx).trans hm))⟩

theorem join (hi : i < 10) : |value i (knot i) - (prior i:ℝ)/2^120| ≤ 1/2^116 := by
  have hv := verified hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  have he : |first (word i) - prior i| ≤ 16 := by rw [← Int.natCast_natAbs];exact_mod_cast hv.1.2
  have ht : |(first (word i):ℝ) - prior i| ≤ 16 := by exact_mod_cast he
  rw [value,Stem.left,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^120)]
  linarith only [ht]

theorem time_domain (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    t ∈ Icc (0:ℝ) 128 := by
  have hl := (Sap.knot_mono.monotone (Nat.zero_le i)).trans ht.1
  have hr := ht.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 10 by omega))
  norm_num [knot] at hl hr
  exact ⟨hl,hr⟩

end
end VortexM2.Sepal
