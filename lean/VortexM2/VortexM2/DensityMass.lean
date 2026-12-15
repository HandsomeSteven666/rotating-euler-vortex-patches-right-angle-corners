import VortexM2.DensityPack
import VortexM2.DensityProduct

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem mass_pos (p : Poly) : 0 ≤ mass p := by
  induction p with
  | nil => simp [mass]
  | cons a p ih => rw [mass];positivity

theorem mass_add (p q : Poly) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass,add]
  | cons a p ih =>
    cases q with
    | nil => simp [mass,add]
    | cons b q =>
      rw [add,mass,mass,mass]
      have h := ih q
      omega

theorem mass_mul (a : ℤ) (p : Poly) : mass (mul a p) = |a| * mass p := by
  induction p with
  | nil => simp [mass,mul]
  | cons b p ih =>
    rw [show mul a (b::p) = a*b::mul a p from rfl,mass,mass,ih,
      Int.natCast_natAbs,Int.natCast_natAbs,abs_mul,mul_add]

theorem mass_prod (q p : Poly) : mass (prod q p) ≤ mass q * mass p := by
  induction p with
  | nil => simp [mass,prod]
  | cons a p ih =>
    rw [prod,mass]
    refine (mass_add _ _).trans ?_
    rw [mass_mul,mass,Int.natCast_natAbs]
    norm_num
    linarith only [ih]

theorem mass_step (X Y : Poly) :
    mass (step X Y) ≤ 88*mass Y + 1936*mass X := by
  unfold step
  refine ((mass_add _ _).trans (add_le_add (mass_add _ _) le_rfl)).trans ?_
  rw [mass_mul,mass,mass_mul,mass_mul]
  norm_num
  exact le_of_eq (by ring)

end
end VortexM2.Density
