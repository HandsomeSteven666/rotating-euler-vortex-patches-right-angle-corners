import VortexM2.BoundaryLogModeGrid

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def joint (h : ℝ) := max h (1/8)
theorem joint_le (hp : h ≤ Real.pi) : joint h ≤ Real.pi :=
  max_le hp (by linarith only [Real.pi_gt_three])
theorem joint_ge (h : ℝ) : h ≤ joint h := le_max_left _ _
theorem joint_pos (h : ℝ) : 0 < joint h := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem joint_end (hh : 1/2^200 ≤ h) : joint h ≤ h*2^200 := by
  apply max_le <;> linarith only [hh]

theorem joint_start (h : ℝ) : Real.pi ≤ joint h * 2^5 := by
  have hl : 1/8 ≤ joint h := le_max_right _ _
  linarith only [hl,Real.pi_lt_four]

theorem joint_rate (h : ℝ) : 1056 ≤ (132:ℕ) ∨ joint h ≤ 1/8 ∧ 132 ≤ (132:ℕ) ∨ joint h = h := by
  rcases le_total h (1/8) with hh|hh
  · exact Or.inr (Or.inl ⟨(max_eq_right hh).le,le_rfl⟩)
  exact Or.inr (Or.inr (max_eq_left hh))

theorem joint_base (hh : 1/2^200 ≤ h) : 0 < h := lt_of_lt_of_le (by positivity) hh

def pairedGrid (hh : 1/2^200 ≤ h) (hp : h ≤ Real.pi) (G : ℝ → ℝ) :=
  (modeGrid (joint_base hh) (joint_ge h) (by decide : 0 < 132) (joint_end hh)).eval G +
  (modeGrid (joint_pos h) (joint_le hp) (by decide : 0 < 1056) (joint_start h)).eval G

theorem paired_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hh : 1/2^200 ≤ h) (hp : h ≤ Real.pi) (hj : j ≤ 30) :
    |moment m F h j - pairedGrid hh hp (fun s => modes m F h s j)| ≤ 4*modeUnit := by
  have hx := joint_base hh
  have h1 := mode_grid_error ht hg hm hx le_rfl hx (joint_ge h)
    (by decide : 0 < 132) (joint_end hh) (joint_le hp) hj (joint_rate h)
  have h2 := mode_grid_error ht hg hm hx (joint_ge h) (joint_pos h) (joint_le hp)
    (by decide : 0 < 1056) (joint_start h) le_rfl hj (Or.inl le_rfl)
  have hn := le_trans (by decide : 1 ≤ 2) hm.1
  have hi := mode_interval hn hg.meas hx le_rfl (joint_ge h) (joint_le hp) j
  have ho := mode_interval hn hg.meas hx (joint_ge h) (joint_le hp) le_rfl j
  rw [moment_interval hx hp,← intervalIntegral.integral_add_adjacent_intervals hi ho,
    pairedGrid,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx,Real.pi_lt_four])
    (by unfold modeUnit;positivity)

end
end VortexM2.BoundaryLog
