import VortexM2.GinkgoPair

open Set hiding prod
namespace VortexM2.Ginkgo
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

def entry (p : Rows) (x y : ℝ) := Alder.value 0 (unpack p) x y/2^94
def gradient (p : Rows) (x y : ℝ) := 2*Alder.dx 0 (unpack p) x y/2^94

def Pair.val (p : Pair) (x y : ℝ) : ℂ := ⟨entry p.r x y,entry p.i x y⟩
def Pair.grad (p : Pair) (x y : ℝ) : ℂ := ⟨gradient p.r x y,gradient p.i x y⟩

variable {M : ℕ} {v₁ : Rows} {c₁ : Pair}

theorem fits (p : Grid) : shape (depth p) p := by
  induction p with
  | nil => intro r hr; simp at hr
  | cons a p ih =>
    intro r hr
    rw [depth]
    rcases List.mem_cons.mp hr with rfl|hh
    · omega
    have h := ih r hh
    omega

theorem positive (j : ℕ) : 0 < bits j := by rw [bits]; split <;> decide

theorem matrix_ok (j : ℕ) (d : Bool) (p : Grid) :
    Exact (bits j) (width j) (matrix j d p) (fun x y => 4*(select d (sheet 0 p y)).eval x) :=
  Pine.grid_ok (positive j) (fits p) (by omega : p.length ≤ p.length-1+1) d _

theorem entry_ok (j : ℕ) (p : Rows) :
    Exact (bits j) (width j) (cell j false p) (fun x y => 2^96*entry p x y) := by
  apply (matrix_ok j false (unpack p)).congr
  intro x y
  rw [select,if_neg (by decide),entry,Alder.value]
  ring

theorem gradient_ok (j : ℕ) (p : Rows) :
    Exact (bits j) (width j) (cell j true p) (fun x y => 2^95*gradient p x y) := by
  apply (matrix_ok j true (unpack p)).congr
  intro x y
  rw [select,if_pos rfl,gradient,Alder.dx]
  ring

theorem packed_ok (j : ℕ) (p : Pair) : Rep (packed j p) 96 p.val :=
  ⟨entry_ok j p.r,entry_ok j p.i⟩
theorem rate_ok (j : ℕ) (p : Pair) : Rep (rate j p) 95 p.grad :=
  ⟨gradient_ok j p.r,gradient_ok j p.i⟩

def coord (t : ℝ) := 2*t-1

theorem derive (v : Rows) (t y : ℝ) :
    HasDerivAt (fun s => entry v (coord s) y) (gradient v (coord t) y) t := by
  have hd : HasDerivAt coord 2 t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul 2).sub_const 1)
  have h := (Alder.path hd (hasDerivAt_const t y) 0 (unpack v)).div_const (2^94)
  simpa only [entry,gradient,zero_mul,add_zero] using h

theorem Pair.derive (p : Pair) (t y : ℝ) :
    HasDerivAt (fun s => p.val (coord s) y) (p.grad (coord t) y) t := by
  have h := (Ginkgo.derive p.r t y).ofReal_comp.add
    ((Ginkgo.derive p.i t y).ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext x
    apply Complex.ext <;> simp [Pair.val]
  · apply Complex.ext <;> simp [Pair.grad]

end
end VortexM2.Ginkgo
