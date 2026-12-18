import VortexM2.PineFrame

open Set hiding prod
namespace VortexM2.Pine
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

open Cedar (shape sheet select Exact row_ok band_ok vertical_ok)

variable {v₀ : Grid}

theorem flat_ok (hk : 0 < k) (hp : shape a v₀) (hv : i+v₀.length ≤ b+1)
    (d : Bool) (w : ℕ) :
    Exact k w (frame k w a b i (flat (k*w) (row k a d) v₀))
      (fun x y => 4*(select d (sheet i v₀ y)).eval x) := by
  induction v₀ generalizing i with
  | nil =>
    rw [flat]
    apply (zero_ok _ _ _ _ _).congr
    intro x y
    simp [sheet,select]
  | cons p q ih =>
    rw [List.length_cons] at hv
    have hh : shape a q := fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have hf := (row_ok hk (hp p (List.mem_cons_self)) d w).times
      (vertical_ok (k:=k) (w:=w) (band_ok (show i ≤ b by omega) (k*w)))
    have hr := row_size k a d p
    rw [flat,frame_step _ _ _ _ _ _ hr.1 hr.2 (by rw [flat_len];omega)]
    apply (hf.plus (ih hh (by omega : i+1+q.length ≤ b+1))).congr
    intro x y
    cases d <;> simp [sheet,select,Polynomial.derivative_C_mul] <;> ring

theorem grid_ok (hk : 0 < k) (hp : shape a v₀) (hv : v₀.length ≤ b+1)
    (d : Bool) (w : ℕ) :
    Exact k w (grid k w a b d v₀) (fun x y => 4*(select d (sheet 0 v₀ y)).eval x) := by
  rw [grid,tree_eq]
  exact flat_ok hk hp (by simpa using hv) d w

end
end VortexM2.Pine
