import VortexM2.GradedBudget
import VortexM2.LensModels

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

open PanelTrace RootGrid

def edge : ℕ → ℝ
  | 0 => 1
  | 1 => 1+Real.log 2
  | 2 => 3
  | 3 => 1+Real.log 96
  | 4 => 6
  | 5 => 7
  | 6 => 10
  | 7 => 20
  | 8 => 40
  | 9 => 78
  | _ => 128

theorem ninety_six : Real.log 96 ∈ Icc (2:ℝ) 5 := by
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 3 by linarith only [Real.exp_one_lt_d9]) 2).trans (by norm_num)
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  rw [show (5:ℝ)=(5:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 5)

theorem edge_order : Monotone edge := by
  apply monotone_nat_of_le_succ
  intro j
  have hh (n : ℕ) (h : 10 ≤ n) : edge n = 128 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  rcases lt_or_ge j 10 with h|h
  · interval_cases j <;> norm_num [edge] <;>
      linarith only [ninety_six.1,ninety_six.2,Real.log_two_gt_d9,Real.log_two_lt_d9]
  rw [hh j h,hh (j+1) (by omega)]

def windows : Grid 1 128 where
  count := 10
  edge := edge
  start := rfl
  stop := rfl
  order := edge_order

def place (i : ℕ) := locate (windows.edge i) (windows.width i)
def actual (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  short m F (Limit.angle (place i x))

def polynomial (p : List ℤ) (x : ℝ) := (10^19/2^84:ℝ)*PanelTrace.polynomial 0 p x

theorem reproduce {p : List ℤ} (hp : p.length ≤ 64) (x : ℝ) :
    interp 64 (polynomial p) x = polynomial p x := by
  have hv := poly_exact (k:=0) (n:=64) (by simpa only [zero_add] using hp :
    0+p.length ≤ 64) x
  rw [Hol.weights] at hv ⊢
  unfold polynomial
  conv => rhs;rhs;rw [← hv]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An interpolation estimate on a single window, independent of the stored integers. -/
def Remainder (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, |f x-interp 64 f x| ≤ 8/10^19

theorem interpolate {p : List ℤ} (hp : p.length ≤ 64) (hr : Remainder G)
    (hc : ∀ j < 64, |G (node 64 j)-polynomial p (node 64 j)| ≤ 1/10^20)
    (hx : x ∈ Icc (-1:ℝ) 1) : |G x-polynomial p x| ≤ 1/10^18 := by
  have he : interp 64 G x - polynomial p x = interp 64 (fun y => G y-polynomial p y) x := by
    conv => lhs;rhs;rw [← reproduce hp x]
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have hi : |interp 64 G x-polynomial p x| ≤ 12/10^20 := by
    rw [he]
    apply le_of_sq_le_sq _ (by positivity)
    exact (Hol.interpolation_bound (by decide : 0 < 64) hx
      (F:=fun y => G y-polynomial p y) (b:=1/10^20) hc).trans (by norm_num)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hr x hx) hi).trans (by norm_num))

end
end VortexM2.Graded
