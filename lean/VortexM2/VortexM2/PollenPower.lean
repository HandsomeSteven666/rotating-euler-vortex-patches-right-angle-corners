import VortexM2.PollenCoeffs

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem norm_bound (hu : ‖U‖ ≤ 1) (n : ℕ) : ‖U^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

theorem real_bound (hu : ‖U‖ ≤ 1) (n : ℕ) : |power U n| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_bound hu _)

theorem powers (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ e) (n : ℕ) :
    ‖U^n-V^n‖ ≤ n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show U^n*U-V^n*V = (U^n-V^n)*U+V^n*(U-V) by ring,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h₁ := (mul_le_of_le_one_right (norm_nonneg _) hu (a:=‖U^n-V^n‖)).trans ih
    have h₂ := (mul_le_of_le_one_left (norm_nonneg _) (norm_bound hv n)).trans hh
    linarith only [h₁,h₂]

def eps : ℝ := 1/2^76

theorem re_close (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ eps) (hn : n ≤ 10) :
    |power U n-power V n| ≤ 12*eps := by
  rw [power,power,← Complex.sub_re]
  have ht : ((n+2:ℕ):ℝ) ≤ 12 := by exact_mod_cast (show n+2 ≤ 12 by omega)
  exact (Complex.abs_re_le_norm _).trans ((powers hu hv hh _).trans
    (mul_le_mul_of_nonneg_right ht (by norm_num [eps])))

theorem product (hx : |x| ≤ a) (hy : |y| ≤ b) (he : |x-s| ≤ c) (hf : |t-y| ≤ d) :
    |x*t-s*y| ≤ a*d+c*b := by
  rw [show x*t-s*y = x*(t-y)+(x-s)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul he hy (abs_nonneg _) ((abs_nonneg _).trans he))

theorem discount (n : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    |9216/((n+1:ℝ)*(n+a))| ≤ 9216 := by
  have hl : 1 ≤ (n+1:ℝ) := by simp
  have hr : 1 ≤ (n:ℝ)+a := by linarith only [ha,Nat.cast_nonneg (α:=ℝ) n]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 9216/((n+1:ℝ)*(n+a)))]
  exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le hl hr)

theorem weight_form (z : ℂ) (g : ℝ) (n : ℕ) : weight z g n =
    9216/((n+1:ℝ)*(n+2:ℝ))*power z n+
    9216/((n+1:ℝ)*(n+3:ℝ))*(g*power z (n+1)) := by
  rw [weight]
  ring

theorem weight_bound (hu : ‖U‖ ≤ 1) (hx : |x| ≤ 2) (n : ℕ) : |weight U x n| ≤ 27648 := by
  rw [weight_form]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) (real_bound hu n)).trans
    (discount n 2 (by norm_num))
  have h₂ := (mul_le_of_le_one_right (abs_nonneg _) (real_bound hu (n+1))).trans hx
  have h₃ := mul_le_mul (discount n 3 (by norm_num)) h₂
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  linarith only [h₁,h₃]

theorem weight_close (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ eps)
    (hx : |x| ≤ 1) (he : |x-y| ≤ eps) (hn : n < 10) :
    |weight U x n-weight V y n| ≤ 1/2^58 := by
  rw [weight_form,weight_form,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (discount n 2 (by norm_num)) (re_close hu hv hh hn.le)
    (abs_nonneg _) (by norm_num)
  have h₂ := product hx (real_bound hv (n+1)) he (re_close hu hv hh (by omega : n+1 ≤ 10))
  have h₃ := mul_le_mul (discount n 3 (by norm_num)) h₂ (abs_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₃).trans (by norm_num [eps])

end
end VortexM2.Pollen
