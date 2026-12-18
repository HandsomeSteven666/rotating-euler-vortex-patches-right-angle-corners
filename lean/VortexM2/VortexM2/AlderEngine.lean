import VortexM2.AlderDiagonal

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

structure Input where
  rows : List ℕ
  sample : ℕ

def Input.data (p : Input) : Grid := p.rows.map (Graded.unpack 13)

def Input.atPoint (p : Input) (x y : ℝ) := value 0 p.data x y/2^110

def arg (x y : ℝ) := (11+50*y-x)/64

def center : ℤ := 11*2^106
def radius : ℤ := -(51*2^106)

def vertical (k b i : ℕ) : Frond.Block :=
  let step := 2*k
  let h := (Calyx.bit (step*(i-1+1))-1)/(Calyx.bit step-1)
  ⟨b,(i:ℤ)*bump k (b-(i-1))*h,(i:ℤ)*(i-1+1:ℕ)⟩

theorem vertical_eq (k b i : ℕ) : vertical k b i = column k b i := by
  simp only [vertical,column,Mask.spread,Mask.radix,Calyx.bit,Nat.shiftLeft_eq,one_mul]

def grad (k w a b : ℕ) : ℕ → Grid → Block
  | _, [] => ⟨a,b,0,0⟩
  | i, p::q =>
      Block.plus k w ((row k a false p).times ((Cedar.vertical (vertical (k*w) b i)).scale 2))
        (grad k w a b (i+1) q)

theorem grad_eq (k w a b i : ℕ) (v : Grid) : grad k w a b i v = derivGrid k w a b i v := by
  induction v generalizing i with
  | nil => rfl
  | cons p q ih => rw [grad,derivGrid,vertical_eq,ih]

def slopeCode (p : Input) :=
  Block.plus 144 25 ((Pine.grid 144 25 12 36 true p.data).scale 50)
    ((grad 144 25 12 36 0 p.data).scale 1)

def crossSection (p : Input) :=
  Frond.Block.plus 144 (diagonal 144 12 36 0 p.data)
    ((Frond.cheb 144 76 (Calyx.row p.sample)).scale (-8))

def test (p : Input) (r : Poly) :=
  decide (p.rows.length ≤ 37) &&
    Cedar.test 144 25 1825 (2^16) (slopeCode p) &&
    Frond.Block.test 144 153 (2^15) (crossSection p) &&
    Calyx.check center radius r 120 p.sample

theorem shape_ok (p : Input) : shape 12 p.data := by
  intro q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  exact Frond.length _ _

variable {entry : Input}

theorem slope_ok (hv : entry.rows.length ≤ 37) :
    Exact 144 25 (slopeCode entry) (fun x y => 4*drift entry.data 1 50 x y) := by
  have hd : entry.data.length ≤ 36+1 := by simpa [Input.data] using hv
  rw [slopeCode,grad_eq]
  simpa only [Int.cast_one,Int.cast_ofNat] using
    drift_ok (by decide : 0 < 144) (by decide : 0 < 25) (shape_ok entry) hd 1 50

end
end VortexM2.Alder
