import VortexM2.GinkgoSteps

open Filter Set
namespace VortexM2.Ginkgo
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

open Laurel (State Region Parameters leading trailing remainder state)
open Willow (Close same)
variable {X₀ Y₀ O O₀ T₀ S D J H K N P : ℂ}
variable {q w : State} {r : Region}
theorem back {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*remainder (state E V S) X Y T T₀ D H K‖ ≤ 1/2^52 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have h := append (hp.field.g.mul (same hc.d)) hc.n
  have b := ((hp.x.mul hp.field.v).add (hp.y.mul hp.t)).mul h
  have d := ((same hc.h).add (same hc.k)).add ((hi.mul hp.field.e).mul (same hc.h))
  have a := ((h₂.add hp.field.u).add b).sub d
  have hu : ‖trailing (state E V S) X Y T D H K‖ ≤ 1/2^61 := by
    rw [second_eq]
    exact a.pass hc.g (by cases r <;> norm_num [Region.size,Region.factor])
  rw [remainder,norm_mul]
  have h₁ := mul_le_mul hp.t.exact hu (norm_nonneg _) (by norm_num)
  have h₂' := mul_le_mul hp.t.gap (d.exact.trans (by norm_num : _ ≤ (21:ℝ)))
    (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at h₁ h₂'
  have he := (norm_add_le _ _).trans (add_le_add h₁ h₂')
  exact (mul_le_mul hz he (norm_nonneg _) ((norm_nonneg _).trans hz)).trans
    (by cases r <;> norm_num [Region.step])

theorem transfer {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*leading (state E V S) X Y O T D J‖ ≤ 1/2^59 ∧
    ‖-Z*remainder (state E V S) X Y T T₀ D H K‖ ≤ 1/2^52 :=
  ⟨front hp hz hc,back hp (by rwa [norm_neg] : ‖-Z‖ ≤ r.step) hc⟩

end
end VortexM2.Ginkgo
