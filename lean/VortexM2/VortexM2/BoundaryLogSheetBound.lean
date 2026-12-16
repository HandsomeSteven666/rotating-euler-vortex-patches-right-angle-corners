import VortexM2.BoundaryLogSheet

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


theorem sheet_bound (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (ha : 1/2^300 ≤ d/2^100) (hx : Away (room d s) (s+x)) (hs : Away (room d s) s)
    (hy : t ∈ Icc 0 Real.pi) (k : ℕ) (hu : ‖u‖ ≤ 1) :
    AnalyticAt ℂ (sheet A m k u x t) Z ∧ ‖sheet A m k u x t Z‖ ≤ 2^19 := by
  have hs' : Away (room d s) (s+0) := by rwa [add_zero]
  obtain ⟨h1,ha1⟩ := h.arg_safe ht hg hm ha hx hy k
  obtain ⟨h2,ha2⟩ := h.arg_safe ht hg hm ha hs' ⟨le_rfl,Real.pi_pos.le⟩ k
  refine ⟨sheet_holo h h1 h2 u,?_⟩
  have hr := baseRadius_size h ht hg hm.1
  have hc := turn_size hm.1 k
    (show -6 ≤ Z.im+(0:ℂ).re by rw [Complex.zero_re];linarith only [(abs_le.mp h.depth).1])
  have hb : ‖1-u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one];linarith only [hu])
  unfold sheet
  dsimp only
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul ((1-u)*_),norm_mul (1-u)]
  refine (add_le_add
    (mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))).trans ?_
  rw [norm_pow,norm_pow,norm_mul]
  calc
    _ ≤ ((9:ℝ)^2+(1*27)^2)*(320+320) + 2*27*(9+27) := by gcongr
    _ ≤ _ := by norm_num

end
end VortexM2.BoundaryLog
