import VortexM2.WillowGrowth

open Filter Set
namespace VortexM2.Willow
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {A₁ A₂ B₁ B₂ : ℂ} {α β μ ν : ℝ}

structure Close (z w : ℂ) (size error : ℝ) : Prop where
  exact : ‖z‖ ≤ size
  approx : ‖w‖ ≤ size
  gap : ‖z-w‖ ≤ error

theorem norm_le_norm_sub_add (z w : ℂ) : ‖z‖ ≤ ‖z-w‖+‖w‖ :=
  calc
    ‖z‖ = ‖z-w+w‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

theorem close (hz : ‖Z‖ ≤ α) (he : ‖Z-W‖ ≤ μ) (hh : α+μ ≤ β) : Close Z W β μ := by
  have h := (norm_nonneg _).trans he
  refine ⟨by linarith only [hz,h,hh],?_,he⟩
  exact (norm_le_norm_sub_add W Z).trans (by rw [norm_sub_rev];linarith only [he,hz,hh])

theorem same (hz : ‖Z‖ ≤ α) : Close Z Z α 0 :=
  ⟨hz,hz,by simp⟩

theorem Close.add (ha : Close A₁ A₂ α μ) (hb : Close B₁ B₂ β ν) :
    Close (A₁+B₁) (A₂+B₂) (α+β) (μ+ν) :=
  ⟨(norm_add_le _ _).trans (add_le_add ha.exact hb.exact),
    (norm_add_le _ _).trans (add_le_add ha.approx hb.approx),by
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add ha.gap hb.gap)⟩

theorem Close.sub (ha : Close A₁ A₂ α μ) (hb : Close B₁ B₂ β ν) :
    Close (A₁-B₁) (A₂-B₂) (α+β) (μ+ν) :=
  ⟨(norm_sub_le _ _).trans (add_le_add ha.exact hb.exact),
    (norm_sub_le _ _).trans (add_le_add ha.approx hb.approx),by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add ha.gap hb.gap)⟩

theorem Close.mul (ha : Close A₁ A₂ α μ) (hb : Close B₁ B₂ β ν) :
    Close (A₁*B₁) (A₂*B₂) (α*β) (μ*β+α*ν) := by
  have hα := (norm_nonneg _).trans ha.exact
  refine ⟨by rw [norm_mul];exact mul_le_mul ha.exact hb.exact (norm_nonneg _) hα,
    by rw [norm_mul];exact mul_le_mul ha.approx hb.approx (norm_nonneg _) hα,?_⟩
  rw [show A₁*B₁-A₂*B₂ = (A₁-A₂)*B₁+A₂*(B₁-B₂) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha.gap hb.exact (norm_nonneg _) ((norm_nonneg _).trans ha.gap))
    (mul_le_mul ha.approx hb.gap (norm_nonneg _) hα)

theorem Close.neg (ha : Close A₁ A₂ α μ) : Close (-A₁) (-A₂) α μ := by
  constructor
  · rw [norm_neg]; exact ha.exact
  · rw [norm_neg];exact ha.approx
  · rw [← neg_sub',norm_neg];exact ha.gap

theorem Close.pass (ha : Close A₁ A₂ α μ) (hb : ‖A₂‖ ≤ β) (hc : μ+β ≤ ν) :
    ‖A₁‖ ≤ ν := (norm_le_norm_sub_add _ _).trans ((add_le_add ha.gap hb).trans hc)

end
end VortexM2.Willow
