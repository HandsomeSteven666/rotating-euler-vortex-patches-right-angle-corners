import VortexM2.AlderVertical

open Set hiding prod
namespace VortexM2.Alder
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

theorem parity (i : ℕ) (x : ℝ) : chebEval i (-x) = (-1:ℝ)^i*chebEval i x := by
  induction i using Nat.twoStepInduction with
  | zero => simp [chebEval]
  | one => simp [chebEval]
  | more i hu hv =>
    rw [chebEval,chebEval,hu,hv,pow_succ,pow_succ]
    ring

def diagonal (k a b : ℕ) : ℕ → Grid → Frond.Block
  | _, [] => Bud.scalar 0
  | i, p::q => Frond.Block.plus k
      (((Frond.cheb k a p).times (Cedar.band k b i)).scale ((-1)^i))
      (diagonal k a b (i+1) q)

theorem diagonal_ok (hp : shape a v₀) (hv : i+v₀.length ≤ b+1) (k : ℕ) :
    Frond.Exact k (diagonal k a b i v₀) (fun x => 4*value i v₀ x (-x)) := by
  induction v₀ generalizing i with
  | nil =>
    apply (Bud.scalar_ok _ _).congr
    intro x
    simp [value,sheet]
  | cons p q ih =>
    rw [List.length_cons] at hv
    have hh : shape a q := fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have hr := Frond.exact_cheb k (D:=a) (hp p List.mem_cons_self)
    have hf := Cedar.band_ok (by omega : i ≤ b) k
    apply (((hr.times hf).scale ((-1)^i)).plus (ih hh
      (by omega : i+1+q.length ≤ b+1))).congr
    intro x
    rw [sum,τ,← chebEval_eq_poly,parity]
    push_cast
    ring

def trace (k a b : ℕ) (v : Grid) (D : ℕ) (p : Poly) :=
  Frond.Block.plus k (diagonal k a b 0 v) ((Frond.cheb k D p).scale (-2))

theorem trace_ok (hp : shape a v₀) (hv : v₀.length ≤ b+1)
    (hs : p.length ≤ D+1) (k : ℕ) :
    Frond.Exact k (trace k a b v₀ D p)
      (fun x => 4*(value 0 v₀ x (-x)-(terms 0 p).eval x)) := by
  apply ((diagonal_ok hp (by simpa using hv : 0+v₀.length ≤ b+1) k).plus
    ((Frond.exact_cheb k hs).scale (-2))).congr
  intro x
  push_cast
  ring

end
end VortexM2.Alder
