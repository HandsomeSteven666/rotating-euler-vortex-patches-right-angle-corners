import VortexM2.PanelProof
import VortexM2.PanelData9
import VortexM2.PanelData10
import VortexM2.PanelData11
import VortexM2.PanelData12

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
open Panels

theorem four : Four :=
  ⟨total (by decide) (by norm_num [capFor]) checked9,
   total (by decide) (by norm_num [capFor]) checked10,
   total (by decide) (by norm_num [capFor]) checked11,
   total (by decide) (by norm_num [capFor]) checked12⟩

/-- The constant part of the upper barrier holds without regularity or
monotonicity assumptions beyond measurability and the elementary cone. -/
theorem ceiling (hm : 9 ≤ m) (hd : d ∈ Icc 0 Real.pi)
    (hG : Measurable G) (hg : Cap G (capFor m) κ) (hp : ∀ s ∈ Ioc 0 Real.pi, 0 < G s) :
    H m G d (capFor m) < 0 :=
  cap_wall hm (four.all hm) hd hG hg hp

#print axioms four
#print axioms ceiling
end
end VortexM2.Barrier
