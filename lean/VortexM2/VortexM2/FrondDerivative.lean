import VortexM2.FrondSecond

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

open Polynomial (eval derivative)
variable {p₀ : Poly} {D : ℕ}

theorem derivative_eq (i : ℕ) (x : ℝ) :
    (derivative (Polynomial.Chebyshev.T ℝ (i:ℤ))).eval x =
      (i:ℝ)*(Polynomial.Chebyshev.U ℝ ((i-1:ℕ):ℤ)).eval x := by
  rw [Polynomial.Chebyshev.T_derivative_eq_U,Polynomial.eval_mul]
  cases i <;> simp

def grad (D : ℕ) : ℕ → Poly → Poly
  | _, [] => []
  | i, a::p => add (mul (a*i) (delay (D-(i-1)) (ladder (i-1)))) (grad D (i+1) p)

def gradKey (k D : ℕ) : ℕ → Poly → ℤ
  | _, [] => 0
  | i, a::p => a*i*bump k (D-(i-1))*Mask.spread (2*k) (i-1+1) + gradKey k D (i+1) p

def gradCost : ℕ → Poly → ℤ
  | _, [] => 0
  | i, a::p => ((a*i).natAbs:ℤ)*(i-1+1:ℕ) + gradCost (i+1) p

theorem grad_encode (hk : 0 < k) (D i : ℕ) (p : Poly) :
    pack k (grad D i p) = gradKey k D i p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [grad,Mask.pack_add,Mask.pack_mul,pack_delay,ladder_pack hk,gradKey,ih]
    ring

theorem grad_mass (D i : ℕ) (p : Poly) : mass (grad D i p) ≤ gradCost i p := by
  induction p generalizing i with
  | nil => simp [mass,gradCost,grad]
  | cons a p ih =>
    rw [grad,gradCost]
    refine (Density.mass_add _ _).trans (add_le_add ?_ (ih _))
    rw [Density.mass_mul,mass_delay,ladder_mass,Int.natCast_natAbs,Nat.cast_add,Nat.cast_one]

theorem grad_real (hc : Circle x z) (hp : i+p₀.length ≤ D+1) :
    value (grad D i p₀) z = z^D*↑((derivative (Sap.terms i p₀)).eval x) := by
  induction p₀ generalizing i with
  | nil => simp [grad,Sap.terms,value]
  | cons a p ih =>
    rw [List.length_cons] at hp
    rw [grad,value_add,value_mul,value_delay,hc.second,
      ← mul_assoc (z^(D-(i-1))),← pow_add,Nat.sub_add_cancel (by omega : i-1 ≤ D),
      ih (by omega),Sap.terms,Polynomial.derivative_add,Polynomial.derivative_C_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,derivative_eq]
    push_cast
    ring

def derivBlock (k D : ℕ) (p : Poly) : Block := ⟨D,gradKey k D 0 p,gradCost 0 p⟩

theorem exact_deriv (hk : 0 < k) (hp : p₀.length ≤ D+1) :
    Exact k (derivBlock k D p₀) (fun x => (derivative (Sap.terms 0 p₀)).eval x) :=
  ⟨grad D 0 p₀,grad_encode hk D 0 _,grad_mass D 0 _,fun _ _ hc => grad_real hc (by simpa using hp)⟩

end
end VortexM2.Frond
