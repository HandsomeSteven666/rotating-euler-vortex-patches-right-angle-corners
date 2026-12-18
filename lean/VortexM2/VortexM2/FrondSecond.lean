import VortexM2.FrondCheb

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

/-- The second-kind polynomial U_j has j+1 equally spaced monomials
after multiplication by z^j. -/
def ladder : ℕ → Poly
  | 0 => [1]
  | i+1 => 1::0::ladder i

theorem ladder_mass (i : ℕ) : mass (ladder i) = (i:ℤ)+1 := by
  induction i with
  | zero => simp [ladder,mass]
  | succ i ih =>
    rw [ladder,mass,mass,ih]
    push_cast
    ring

theorem ladder_pack (hk : 0 < k) (i : ℕ) :
    pack k (ladder i) = Mask.spread (2*k) (i+1) := by
  have hh : (radix (2*k):ℤ) = (radix k:ℤ)^2 := by
    rw [radix,radix,Nat.mul_comm 2 k,pow_mul,Nat.cast_pow]
  have hp : 0 < 2*k := by omega
  induction i with
  | zero =>
    rw [Mask.spread_eq hp]
    simp [ladder,pack]
  | succ i ih =>
    rw [ladder,pack,pack,ih,Mask.step hp (i+1),Nat.cast_add,Nat.cast_one,Nat.cast_mul,hh]
    ring

theorem ladder_step (i : ℕ) (z : ℂ) :
    value (ladder (i+1)) z = 1+z^2*value (ladder i) z := by
  rw [ladder,value,value,Int.cast_one,Int.cast_zero]
  ring

theorem Circle.quad (hc : Circle x z) : 1+z^2 = z*(2*x) := by
  rw [← hc.coord,mul_add,mul_inv_cancel₀ hc.ne]
  ring

theorem Circle.second (hc : Circle x z) (i : ℕ) :
    value (ladder i) z = z^i*↑((Polynomial.Chebyshev.U ℝ (i:ℤ)).eval x) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [ladder,value]
  | one =>
    rw [ladder_step]
    simp only [ladder,value,Int.cast_one,Nat.cast_one,Polynomial.Chebyshev.U_one,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,pow_one,Complex.ofReal_mul,
      Complex.ofReal_ofNat,mul_zero,add_zero,mul_one]
    exact hc.quad
  | more i h0 h1 =>
    have he : value (ladder (i+2)) z =
        (1+z^2)*value (ladder (i+1)) z - z^2*value (ladder i) z := by
      rw [ladder_step (i+1),ladder_step i]
      ring
    rw [he,hc.quad,h0,h1]
    push_cast
    rw [Polynomial.Chebyshev.U_add_two,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    push_cast
    ring

end
end VortexM2.Frond
