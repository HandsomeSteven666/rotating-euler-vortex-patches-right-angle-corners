import VortexM2.AlderTransport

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

def column (k b i : ℕ) : Frond.Block :=
  ⟨b,(i:ℤ)*bump k (b-(i-1))*(Mask.spread (2*k) (i-1+1):ℤ),(i:ℤ)*(i-1+1:ℕ)⟩

theorem column_ok (hk : 0 < k) (hi : i ≤ b) :
    Frond.Exact k (column k b i) (fun y => (τ i).derivative.eval y) := by
  refine ⟨mul (i:ℤ) (delay (b-(i-1)) (Frond.ladder (i-1))),?_,?_,fun y z hz => ?_⟩
  · rw [Mask.pack_mul,Frond.pack_delay,Frond.ladder_pack hk,column,mul_assoc]
  · rw [Density.mass_mul,Frond.mass_delay,Frond.ladder_mass,column,
      abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_add,Nat.cast_one]
  rw [Frond.value_mul,Frond.value_delay,hz.second,← mul_assoc (z^(b-(i-1))),← pow_add,
    Nat.sub_add_cancel (by omega : i-1 ≤ b),column,τ]
  simp only [Frond.derivative_eq]
  push_cast
  ring

def derivGrid (k w a b : ℕ) : ℕ → Grid → Block
  | _, [] => ⟨a,b,0,0⟩
  | i, p::q =>
      Block.plus k w ((row k a false p).times ((Cedar.vertical (column (k*w) b i)).scale 2))
        (derivGrid k w a b (i+1) q)

theorem derivGrid_ok (hk : 0 < k) (hw : 0 < w) (hp : shape a v₀)
    (hv : i+v₀.length ≤ b+1) :
    Exact k w (derivGrid k w a b i v₀) (fun x y => 4*dy i v₀ x y) := by
  induction v₀ generalizing i with
  | nil =>
    intro _
    refine ⟨[],rfl,le_rfl,by trivial,fun x y Z W _ _ => ?_⟩
    simp [Cedar.eval,dy,upright]
  | cons p q ih =>
    rw [List.length_cons] at hv
    have hh : shape a q := fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have ht := (Cedar.vertical_ok (k:=k) (w:=w) (column_ok (Nat.mul_pos hk hw)
      (by omega : i ≤ b))).scale 2
    have hf := Cedar.row_ok hk (hp p List.mem_cons_self) false w
    apply ((hf.times ht).plus (ih hh (by omega : i+1+q.length ≤ b+1))).congr
    intro x y
    rw [sum_y,select,if_neg (by decide)]
    push_cast
    ring

def checkBlock (k w a b : ℕ) (h l : ℤ) (p : Grid) :=
  Block.plus k w ((Pine.grid k w a b true p).scale l) ((derivGrid k w a b 0 p).scale h)

theorem drift_ok (hk : 0 < k) (hw : 0 < w) (hp : shape a v₀)
    (hv : v₀.length ≤ b+1) (h l : ℤ) :
    Exact k w (checkBlock k w a b h l v₀) (fun x y => 4*drift v₀ h l x y) := by
  apply (((Pine.grid_ok hk hp hv true w).scale l).plus
    ((derivGrid_ok hk hw hp (by simpa using hv : 0+v₀.length ≤ b+1)).scale h)).congr
  intro x y
  rw [drift,dx,select,if_pos rfl]
  ring

end
end VortexM2.Alder
