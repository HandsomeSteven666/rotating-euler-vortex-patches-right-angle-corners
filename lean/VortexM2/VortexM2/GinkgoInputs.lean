import VortexM2.GinkgoField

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

open Laurel (band)
theorem one_ok (j : ℕ) (p : Myrtle.Input) : Exact (bits j) (width j) (one j p)
    (fun x y => 2^112*p.atPoint x y) := by
  apply (matrix_ok j false p.data).congr
  intro x y
  rw [Myrtle.Input.atPoint,Alder.value,select,if_neg (by decide)]
  ring

theorem input_ok (j : ℕ) (p : Myrtle.Pair) : Rep (input j p) 112 p.val :=
  ⟨one_ok j p.r,one_ok j p.i⟩

theorem realOnly_ok (j : ℕ) (p : Myrtle.Input) :
    Rep (realOnly j p) 112 (fun x y => (p.atPoint x y:ℂ)) := by
  refine ⟨one_ok j p,?_⟩
  apply (Cedar.scalar_ok (bits j) (width j) 0).congr
  intro x y
  simp

theorem offset_ok (j w : ℕ) :
    Exact (bits j) (width j) (offset j w) (fun _ y => 2^111*Laurel.atY w y) := by
  rw [offset,column_eq _ _ (show (Laurel.row w).length ≤ 41+1 from Frond.length 42 w)]
  apply (Cedar.along_y (bits j) (width j) (a:=41) (Frond.length 42 w)).congr
  intro x y
  rw [Laurel.atY,Calyx.value,Laurel.row]
  ring

theorem fixed_ok (m j : ℕ) (p : Bool) :
    Rep (fixed m j p) 111 (fun _ y => Laurel.turn m p y) := by
  constructor
  · apply ((offset_ok j _).scale (-1)).congr
    intro x y
    cases p <;> simp [Laurel.turn,Maple.pick,Laurel.base]
  apply ((offset_ok j _).scale (if p then -1 else 1)).congr
  intro x y
  cases p <;> simp [Laurel.turn,Maple.pick,Laurel.base]

theorem growth_ok (j : ℕ) : Exact (bits j) (width j) (growth j)
    (fun x _ => 2^121*Laurel.estimate j x) := by
  apply (Cedar.along_x (bits j) (width j)
    (show (digits j).length ≤ (digits j).length-1+1 by omega)).congr
  intro x y
  rw [Laurel.estimate,Stem.poly,digits]
  ring

theorem shift_ok (m j : ℕ) (p : Bool) :
    Rep (shift m j p) (bumpSize j) (fun x y => Laurel.Yval j x*Laurel.turn m p y) := by
  by_cases hj : j = 7
  · simp only [shift,bumpSize,Laurel.Yval,if_pos hj]
    exact (fixed_ok m j p).real (growth_ok j)
  simp only [shift,bumpSize,Laurel.Yval,if_neg hj,one_mul]
  exact (fixed_ok m j p).raise 10

theorem axis_ok {u₁ : Code j} {f : ℝ → ℝ → ℂ} (hu : Rep u₁ a f) :
    Rep (u₁.real (axis j)) (bumpSize j+a) (fun x y => Laurel.Xval j x*f x y) := by
  by_cases hj : j = 7
  · have h : Exact (bits j) (width j) (Cedar.scalar (2^232)) (fun _ _ => 2^232*(1:ℝ)) := by
      apply (Cedar.scalar_ok _ _ _).congr
      intro x y
      norm_num
    simp only [axis,bumpSize,Laurel.Xval,if_pos hj]
    have hh := hu.real (b:=232) (h₀:=fun _ => 1) h
    simpa only [Complex.ofReal_one] using hh
  simp only [axis,bumpSize,Laurel.Xval,if_neg hj]
  exact hu.real (growth_ok j)

end
end VortexM2.Ginkgo
