import VortexM2.SapData2
import VortexM2.SapData3
import VortexM2.ChebSecondDerivative

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Polynomial

def terms : ℕ → List ℤ → Polynomial ℝ
  | _, [] => 0
  | i, w::p => C (w:ℝ)*Chebyshev.T ℝ (i:ℤ) + terms (i+1) p

theorem ends_right (i : ℕ) (p : List ℤ) : (terms i p).eval 1 = (ends p).2 := by
  induction p generalizing i with
  | nil => simp [terms,ends]
  | cons w p ih =>
    rw [terms,eval_add,eval_mul,eval_C,Chebyshev.T_eval_one,mul_one,ih]
    simp [ends]

theorem ends_left (i : ℕ) (p : List ℤ) :
    (terms i p).eval (-1) = (Chebyshev.T ℝ (i:ℤ)).eval (-1)*(ends p).1 := by
  induction p generalizing i with
  | nil => simp [terms,ends]
  | cons w p ih =>
    have ht : (Chebyshev.T ℝ ((i+1:ℕ):ℤ)).eval (-1) =
        -(Chebyshev.T ℝ (i:ℤ)).eval (-1) := by
      simp [Chebyshev.T_eval_neg_one,Int.negOnePow_succ]
    rw [terms,eval_add,eval_mul,eval_C,ih,ht,ends]
    push_cast
    ring

def sheet (m n : ℕ) := (if m = 2 then data2 else data3).getD n []
def coeffs (m n i : ℕ) := row ((sheet m n).getD i 0)

theorem joint (m : ℕ) (hn : n < 19) :
    (ends (coeffs m n 0)).1 = 0 ∧
    ∀ i, i+1 < 10 → (ends (coeffs m n (i+1))).1 = (ends (coeffs m n i)).2 := by
  have hc : check (if m = 2 then data2 else data3) = true := by
    split
    · exact checked2
    · exact checked3
  have hv : valid (sheet m n) = true := take_valid hc hn
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact ⟨joins_zero hv.2 (by rw [hv.1];decide),fun _ hi => joins_next hv.2 (by rw [hv.1];exact hi)⟩

def knot : ℕ → ℝ
  | 0 => 0
  | i+1 => 2^i/4

def span (i : ℕ) := knot (i+1)-knot i

theorem positive (i : ℕ) : 0 < span i := by
  cases i with
  | zero => norm_num [span,knot]
  | succ i =>
    rw [span,knot,knot,pow_succ]
    linarith only [show 0 < (2:ℝ)^i by positivity]

def segment (m n i : ℕ) : Polynomial ℝ :=
  C (1/2^(101-3*n):ℝ) *
    (terms 0 (coeffs m n i)).comp (C (2/span i)*(Polynomial.X-C (knot i))-1)

def curve (m n i : ℕ) (t : ℝ) := (segment m n i).eval t
def slope (m n i : ℕ) (t : ℝ) := (segment m n i).derivative.eval t

theorem begin_curve (m n i : ℕ) :
    curve m n i (knot i) = 1/2^(101-3*n)*(ends (coeffs m n i)).1 := by
  simp only [curve,segment,eval_mul,eval_C,eval_comp,eval_sub,eval_X,sub_self,mul_zero,
    eval_one,zero_sub,ends_left,Nat.cast_zero,Chebyshev.T_zero,one_mul]

theorem end_curve (m n i : ℕ) :
    curve m n i (knot (i+1)) = 1/2^(101-3*n)*(ends (coeffs m n i)).2 := by
  have he : 2/span i*(knot (i+1)-knot i)-1 = 1 := by
    rw [← show span i = knot (i+1)-knot i from rfl,div_mul_cancel₀ _ (positive i).ne']
    norm_num
  simp only [curve,segment,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,he,ends_right]

end
end VortexM2.Sap
