import VortexM2.FrondBlock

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

open Polynomial (eval)
open Polynomial.Chebyshev (T)
variable {a₀ : ℤ} {p₀ : Poly} {D : ℕ}

theorem Circle.basis (hc : Circle x z) (i : ℕ) :
    z^i+(z⁻¹)^i = 2*↑((Polynomial.Chebyshev.T ℝ (i:ℤ)).eval x) := by
  have he := complexChebEval_two_roots (mul_inv_cancel₀ hc.ne) hc.coord i
  rw [complexChebEval_real,chebEval_eq_poly] at he
  rw [he]
  ring

theorem Circle.mirror (hc : Circle x z) (hi : i ≤ D) :
    z^(D+i)+z^(D-i) = z^D*(2*↑((Polynomial.Chebyshev.T ℝ (i:ℤ)).eval x)) := by
  rw [← hc.basis i,mul_add,← pow_add,inv_pow,pow_sub₀ _ hc.ne hi]

def pair (D i : ℕ) (a : ℤ) : Poly := add (delay (D+i) [a]) (delay (D-i) [a])

def stream (D : ℕ) : ℕ → Poly → Poly
  | _, [] => []
  | i, a::p => add (pair D i a) (stream D (i+1) p)

def key (k D : ℕ) : ℕ → Poly → ℤ
  | _, [] => 0
  | i, a::p => (bump k (D+i)+bump k (D-i))*a+key k D (i+1) p

theorem encode (k D i : ℕ) (p : Poly) : pack k (stream D i p) = key k D i p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [stream,Mask.pack_add,pair,Mask.pack_add,pack_delay,pack_delay,ih,key,pack,pack]
    ring

theorem size (D i : ℕ) (p : Poly) : mass (stream D i p) ≤ 2*mass p := by
  induction p generalizing i with
  | nil => simp [mass,stream]
  | cons a p ih =>
    rw [stream,pair]
    refine (Density.mass_add _ _).trans ((add_le_add (Density.mass_add _ _) (ih _)).trans ?_)
    rw [mass_delay,mass_delay,mass,mass,mass]
    linarith

theorem real (hc : Circle x z) (hp : i+p₀.length ≤ D+1) :
    value (stream D i p₀) z = z^D*((2*(Sap.terms i p₀).eval x:ℝ):ℂ) := by
  induction p₀ generalizing i with
  | nil => simp [stream,value,Sap.terms]
  | cons a p ih =>
    rw [List.length_cons] at hp
    rw [stream,pair,value_add,value_add,value_delay,value_delay,value,value,
      ih (by omega),Sap.terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    push_cast
    linear_combination (norm := ring) (a:ℂ)*hc.mirror (by omega : i ≤ D)

def cheb (k D : ℕ) (p : Poly) : Block := ⟨D,key k D 0 p,2*mass p⟩

theorem exact_cheb (k : ℕ) (hp : p₀.length ≤ D+1) :
    Exact k (cheb k D p₀) (fun x => 2*(Sap.terms 0 p₀).eval x) :=
  ⟨stream D 0 p₀,encode k D 0 _,size D 0 _,fun _ _ hc => real hc (by simpa using hp)⟩

end
end VortexM2.Frond
