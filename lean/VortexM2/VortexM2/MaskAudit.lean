import VortexM2.MaskSigned

open MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly val mul add)
open Density (mass prod)
variable {q : ℕ} {v : ℤ}

def accept (k n q : ℕ) (v : ℤ) : Bool :=
  let x := v+(q:ℤ)*spread k n
  decide (0 < k) && decide (2*q < radix k) && decide (0 ≤ x) &&
    decide (x.toNat &&& ((2*q-1)*spread k n) = x.toNat)

theorem sound (hc : 2*mass A < radix k) (ha : accept k n q (pack k A) = true) :
    mass A ≤ (n:ℤ)*q := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ha
  exact digit_limit ha.1.1.1 ha.1.1.2 hc ha.2 (Int.toNat_of_nonneg ha.1.2).symm

theorem value (hc : 2*mass A < radix k) (ha : accept k n q (pack k A) = true)
    (hx : |x| ≤ 1) : |val A x| ≤ (n:ℝ)*q :=
  (Density.mass_bound _ hx).trans (by exact_mod_cast sound hc ha)

theorem pack_add (k : ℕ) (p q : Poly) : pack k (add p q) = pack k p + pack k q := by
  induction p generalizing q with
  | nil => simp [pack,add]
  | cons a p ih =>
    cases q with
    | nil => simp [pack,add]
    | cons b q =>
      rw [add,pack,ih,pack,pack]
      ring

theorem pack_mul (k : ℕ) (a : ℤ) (p : Poly) : pack k (mul a p) = a*pack k p := by
  induction p with
  | nil => simp [pack,mul]
  | cons b p ih =>
    rw [show mul a (b::p) = a*b::mul a p from rfl,pack,pack,ih]
    ring

theorem pack_prod (k : ℕ) (q p : Poly) : pack k (prod q p) = pack k q * pack k p := by
  induction p with
  | nil => simp [pack,prod]
  | cons a p ih =>
    rw [prod,pack_add,pack_mul,pack,pack,ih]
    ring

end
end VortexM2.Mask
