import VortexM2.HazelRecover
import VortexM2.HazelSizes

open Set hiding prod
namespace VortexM2.Hazel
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

theorem pass20 : Pass 2 false tile20 := by
  have hh := Bool.and_eq_true_iff.mp small20
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a20r,a20i⟩,Bool.and_eq_true_iff.mpr ⟨b20r,b20i⟩⟩

theorem pass21 : Pass 2 true tile21 := by
  have hh := Bool.and_eq_true_iff.mp small21
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a21r,a21i⟩,Bool.and_eq_true_iff.mpr ⟨b21r,b21i⟩⟩

theorem pass30 : Pass 3 false tile30 := by
  have hh := Bool.and_eq_true_iff.mp small30
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a30r,a30i⟩,Bool.and_eq_true_iff.mpr ⟨b30r,b30i⟩⟩

theorem pass31 : Pass 3 true tile31 := by
  have hh := Bool.and_eq_true_iff.mp small31
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a31r,a31i⟩,Bool.and_eq_true_iff.mpr ⟨b31r,b31i⟩⟩

variable {F : ℝ → ℝ} {M : ℝ}

def data (m : ℕ) (p : Bool) := if m = 2 then (if p then tile21 else tile20)
  else if p then tile31 else tile30

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) : Pass m p (data m p) := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact pass20
  · exact pass21
  · exact pass30
  exact pass31

def packet (m : ℕ) (y : ℝ) : Clover.Packet :=
  fun _ p => witness (data m p) y (Willow.shiftAt m p y)

theorem works (hp : Aspen.Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Willow.Works m y (packet m y) :=
  fun _ hx p => sound hp (passed hp.order p) hx hy

def phase (y : ℝ) := Limit.angle (Graded.place 9 y)

theorem piece (hp : Aspen.Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Piece m F (phase y) 1 (Real.exp 1) (packet m y) :=
  Willow.piece hp hy (works hp hy)

theorem chain (hp : Aspen.Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (phase y) 1 (Real.exp 1) (packet m y) (packet m y) 0
      (Oak.loss 1 (Real.exp 1) Oak.tolerance) :=
  Willow.chain hp hy (works hp hy)

end
end VortexM2.Hazel
