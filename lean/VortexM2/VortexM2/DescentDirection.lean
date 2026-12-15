import VortexM2.DescentMinimum
import VortexM2.RankInverse
import VortexM2.NewtonDerivative

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

theorem direction (hin : Function.Injective A) (hA : ‖A‖ ≤ preconditionerCap)
    (hD : ‖newtonDerivative A D‖ ≤ contractionCap) (b : E) :
    ∃ v : E, D v = -b ∧ ‖v‖ ≤ 18880*‖b‖ := by
  have hs : Function.Surjective D := by
    have he : Rank.identity + (D - Rank.identity) = D := add_sub_cancel Rank.identity D
    have hu : Function.Surjective (Rank.identity + (D - Rank.identity)) := by
      apply Rank.lifted_onto hin
      rw [he]
      exact hD.trans_lt (by norm_num [contractionCap])
    rwa [he] at hu
  obtain ⟨v,hv⟩ := hs (-b)
  have h1 := ((newtonDerivative A D).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  change ‖v - A (D v)‖ ≤ _ at h1
  rw [hv] at h1
  have h2 := (A.le_opNorm (-b)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [norm_neg] at h2
  have h3 := norm_add_le (v - A (-b)) (A (-b))
  rw [sub_add_cancel] at h3
  refine ⟨v,hv,?_⟩
  unfold contractionCap at h1
  unfold preconditionerCap at h2
  linarith only [h1,h2,h3]

end
end VortexM2.Descent
