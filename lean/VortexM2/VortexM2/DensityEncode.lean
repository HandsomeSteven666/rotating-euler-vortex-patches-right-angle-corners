import VortexM2.DensityPack
import VortexM2.DensityProduct

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem pack_add (p q : Poly) : pack (add p q) = pack p + pack q := by
  induction p generalizing q with
  | nil => simp [pack,add]
  | cons a p ih =>
    cases q with
    | nil => simp [pack,add]
    | cons b q =>
      rw [add,pack,ih,pack,pack]
      ring

theorem pack_mul (a : ℤ) (p : Poly) : pack (mul a p) = a*pack p := by
  induction p with
  | nil => simp [pack,mul]
  | cons b p ih =>
    rw [show mul a (b::p) = a*b::mul a p from rfl,pack,pack,ih]
    ring

theorem pack_prod (q p : Poly) : pack (prod q p) = pack q * pack p := by
  induction p with
  | nil => simp [pack,prod]
  | cons a p ih =>
    rw [prod,pack_add,pack_mul,pack,pack,ih]
    ring

theorem pack_step (X Y : Poly) :
    pack (step X Y) = (2*radix-86)*pack Y - 1936*pack X := by
  rw [step,pack_add,pack_add,pack_mul,pack_mul,pack,pack_mul]
  ring

theorem pack_series (A X Y : Poly) :
    pack (series A X Y) = compute A (pack X) (pack Y) := by
  induction A generalizing X Y with
  | nil => rfl
  | cons a A ih => rw [series,pack_add,pack_mul,ih,pack_step,compute]

theorem pack_error (A H : Poly) : pack (error A H) = raw A H := by
  have he : pack (coeff A) = compute A 1 (radix-43) := by
    rw [coeff,pack_series]
    simp [pack,sub_eq_add_neg,add_comm]
  unfold error raw bottom
  simp only [pack_add,pack_mul,pack_prod,pack,he]
  ring

end
end VortexM2.Density
