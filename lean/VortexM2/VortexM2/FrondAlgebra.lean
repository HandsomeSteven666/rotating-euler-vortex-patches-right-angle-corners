import VortexM2.MaskModels
import VortexM2.ComplexChebPair

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem value_add (p q : Poly) (z : ℂ) : value (add p q) z = value p z + value q z := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q =>
      rw [add,value,value,value,ih,Int.cast_add]
      ring

theorem value_mul (a : ℤ) (p : Poly) (z : ℂ) : value (mul a p) z = a*value p z := by
  induction p with
  | nil => simp [mul,value]
  | cons b p ih =>
    rw [show mul a (b::p) = a*b::mul a p from rfl,value,value,ih,Int.cast_mul]
    ring

theorem value_prod (q p : Poly) (z : ℂ) : value (prod q p) z = value q z * value p z := by
  induction p with
  | nil => simp [prod,value]
  | cons a p ih =>
    rw [prod,value_add,value_mul,value,value,ih]
    push_cast
    ring

theorem value_bound (p : Poly) (hz : ‖Z‖ = 1) : ‖value p Z‖ ≤ (mass p:ℝ) := by
  induction p with
  | nil => simp [mass,value]
  | cons a p ih =>
    rw [value,mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp
    rw [norm_mul,hz,one_mul]
    exact ih

def delay : ℕ → Poly → Poly
  | 0, p => p
  | n+1, p => 0::delay n p

def bump (k n : ℕ) : ℤ := (↑(1 <<< (k*n) : ℕ):ℤ)

theorem bump_eq (k n : ℕ) : bump k n = (radix k:ℤ)^n := by
  rw [bump,Nat.shiftLeft_eq,one_mul,pow_mul,radix,Nat.cast_pow]

theorem pack_delay (k n : ℕ) (p : Poly) : pack k (delay n p) = bump k n*pack k p := by
  rw [bump_eq]
  induction n with
  | zero => simp [delay]
  | succ n ih => rw [delay,pack,ih,pow_succ];ring

theorem mass_delay (n : ℕ) (p : Poly) : mass (delay n p) = mass p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [delay,mass,ih]

theorem value_delay (n : ℕ) (p : Poly) (z : ℂ) :
    value (delay n p) z = z^n*value p z := by
  induction n with
  | zero => simp [delay]
  | succ n ih =>
    rw [delay,value,Int.cast_zero,zero_add,ih,pow_succ]
    ring

end
end VortexM2.Frond
