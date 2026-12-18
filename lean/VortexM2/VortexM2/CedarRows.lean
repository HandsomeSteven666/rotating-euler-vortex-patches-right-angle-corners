import VortexM2.CedarAxes

open Set hiding prod
namespace VortexM2.Cedar
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

abbrev Grid := List Poly

def band (k a i : ℕ) : Frond.Block :=
  ⟨a,bump k (a+i)+bump k (a-i),2⟩

theorem band_ok (hi : i ≤ a) (k : ℕ) :
    Frond.Exact k (band k a i) (fun y => 2*chebEval i y) := by
  refine ⟨Frond.pair a i 1,?_,?_,fun y z hz => ?_⟩
  · rw [Frond.pair,Mask.pack_add,Frond.pack_delay,Frond.pack_delay,pack,pack,
      mul_zero,add_zero,mul_one,mul_one]
    rfl
  · rw [Frond.pair]
    refine (Density.mass_add _ _).trans ?_
    rw [Frond.mass_delay,Frond.mass_delay]
    change mass [1]+mass [1] ≤ 2
    decide
  · rw [Frond.pair,Frond.value_add,Frond.value_delay,Frond.value_delay,Disk.value,Disk.value,
      mul_zero,add_zero,Int.cast_one,mul_one,mul_one,hz.mirror hi,band,← chebEval_eq_poly]
    push_cast
    rfl

def sheet : ℕ → Grid → ℝ → Polynomial ℝ
  | _, [], _ => 0
  | i, p::q, y => Polynomial.C (chebEval i y)*terms 0 p + sheet (i+1) q y

def select (d : Bool) (p : Polynomial ℝ) := if d then p.derivative else p

def row (k a : ℕ) (d : Bool) (p : Poly) :=
  if d then (horizontal (Frond.derivBlock k a p)).scale 2
  else horizontal (Frond.cheb k a p)

def load (k w a b : ℕ) (d : Bool) : ℕ → Grid → Block
  | _, [] => scalar 0
  | i, p::q => Block.plus k w
      ((row k a d p).times (vertical (band (k*w) b i))) (load k w a b d (i+1) q)

theorem row_ok (hk : 0 < k) (hp : p.length ≤ a+1) (d : Bool) (w : ℕ) :
    Exact k w (row k a d p) (fun x _ => 2*(select d (terms 0 p)).eval x) := by
  cases d
  · exact along_x k w hp
  apply ((derivative_x hk w hp).scale 2).congr
  intro x y
  simp [select]

def shape (a : ℕ) (v : Grid) := ∀ p ∈ v, p.length ≤ a+1

variable {v₀ : Grid}

theorem load_ok (hk : 0 < k) (hp : shape a v₀) (hv : i+v₀.length ≤ b+1)
    (d : Bool) (w : ℕ) :
    Exact k w (load k w a b d i v₀) (fun x y => 4*(select d (sheet i v₀ y)).eval x) := by
  induction v₀ generalizing i with
  | nil =>
    apply (scalar_ok k w 0).congr
    intro x y
    simp [sheet,select]
  | cons p q ih =>
    rw [List.length_cons] at hv
    have hh : shape a q := fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have hf := (row_ok hk (hp p (List.mem_cons_self)) d w).times
      (vertical_ok (k:=k) (w:=w) (band_ok (show i ≤ b by omega) (k*w)))
    apply (hf.plus (ih hh (by omega : i+1+q.length ≤ b+1))).congr
    intro x y
    cases d <;> simp [sheet,select,Polynomial.derivative_C_mul] <;> ring

end
end VortexM2.Cedar
