import VortexM2.DensityEngine
import VortexM2.WindowTrace
import VortexM2.WallPoly

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem prod_val (q p : Poly) (x : ℝ) : val (prod q p) x = val q x * val p x := by
  induction p with
  | nil => simp [val,prod]
  | cons a p ih =>
    rw [prod,sum_val,mul_val,val,val,ih]
    push_cast
    ring

theorem mass_bound (A : Poly) (hx : |x| ≤ 1) : |val A x| ≤ (mass A:ℝ) := by
  induction A with
  | nil => simp [val,mass]
  | cons a A ih =>
    rw [val,mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs]
    refine (abs_add_le (a:ℝ) (x*val A x)).trans (add_le_add ?_ ?_)
    · simp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

def coord (z : ℝ) := 88*z-1

theorem step_val (X Y : Poly) (x : ℝ) :
    val (step X Y) x = 2*(x-43)*val Y x - 44^2*val X x := by
  rw [step,sum_val,sum_val,mul_val,mul_val,val,mul_val]
  push_cast
  ring

def decode (A : Poly) : List ℚ := A.map fun a => (a:ℚ)/(scale:ℚ)

theorem coords (hz : z ∈ Icc (0:ℝ) (1/44)) : |coord z| ≤ 1 := by
  rw [coord,abs_le]
  constructor <;> linarith only [hz.1,hz.2]

end
end VortexM2.Density
