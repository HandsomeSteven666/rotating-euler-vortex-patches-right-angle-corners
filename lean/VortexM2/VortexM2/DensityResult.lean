import VortexM2.DensityCost
import VortexM2.DensityDigit
import VortexM2.DensityBound
import VortexM2.DensityData2
import VortexM2.DensityData3

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem sound (h : test A H = true) : valid A H = true := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := extract_ok 224 ((error_cost A H).trans_lt h.1)
  rw [pack_error] at he
  exact decide_eq_true (he.trans h.2)

set_option maxRecDepth 4096 in
theorem original2 : decode a2 = newCoefficients := by decide +kernel

set_option maxRecDepth 4096 in
theorem original3 : decode a3 = Low.c3 := by decide +kernel

def Certified (P : ℝ → ℝ) (H : Poly) : Prop :=
  ∀ z ∈ Icc (0:ℝ) (1/44), |mellinF0 P z - short H z| ≤ 1/10^15

theorem two : Certified P2 h2 :=
  fun _ hz => estimate (sound test2) (by rw [original2]) hz

theorem three : Certified P3 h3 :=
  fun _ hz => estimate (sound test3) (by rw [original3]) hz

end
end VortexM2.Density
