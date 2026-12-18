import VortexM2.CalyxSound

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {l w : ℕ} {a₀ b₀ : ℤ}

theorem between (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hp : x < y)
    (hn : n ≤ 76) : |chebEval n x-chebEval n y| ≤ 8192*|x-y| := by
  obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope (chebEval n) hp
    (chebEval_continuous n).continuousOn (chebEval_differentiable n).differentiableOn
  have hl := chebEval_deriv_abs_le n
    (abs_lt.mpr ⟨lt_of_le_of_lt hx.1 hc.1,lt_of_lt_of_le hc.2 hy.2⟩)
  rw [hd,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hp).ne')] at hl
  have hn' : (n:ℝ) ≤ 76 := by exact_mod_cast hn
  rw [abs_sub_comm,abs_sub_comm x y]
  exact hl.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 2).trans (by norm_num)) (abs_nonneg _))

theorem basis_lip (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hn : n ≤ 76) :
    |chebEval n x-chebEval n y| ≤ 8192*|x-y| := by
  rcases lt_trichotomy x y with h|h|h
  · exact between hx hy h hn
  · simp [h]
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact between hy hx h hn

theorem terms_lip (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hl : i+A.length ≤ 77) :
    |(terms i A).eval x-(terms i A).eval y| ≤ (Density.mass A:ℝ)*(8192*|x-y|) := by
  induction A generalizing i with
  | nil => simp [terms,Density.mass]
  | cons a p ih =>
    rw [List.length_cons] at hl
    rw [terms,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_C,← chebEval_eq_poly,← chebEval_eq_poly,
      add_sub_add_comm,← mul_sub,Density.mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,
      Int.cast_abs,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (by omega)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (basis_lip hx hy (by omega)) (abs_nonneg _)

theorem replace_arg (hc : check a₀ b₀ A l w = true) (hm : Density.mass A ≤ 32*2^l)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : arg a₀ b₀ y ∈ Icc (-1:ℝ) 1) (he : |x-arg a₀ b₀ y| ≤ 1/2^100) :
    |value A l x-image w y| ≤ 1/2^81 := by
  refine (abs_sub_le _ (value A l (arg a₀ b₀ y)) _).trans
    ((add_le_add le_rfl (sound hc hy)).trans ?_)
  have hl : 0+A.length ≤ 77 := by
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simpa only [Nat.zero_add] using hc.1
  have hv : (Density.mass A:ℝ) ≤ 32*2^l := by exact_mod_cast hm
  have hg := (terms_lip hx ha hl).trans
    (mul_le_mul hv (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8192))
      (by positivity) (by positivity))
  rw [value,value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [hg]

end
end VortexM2.Calyx
