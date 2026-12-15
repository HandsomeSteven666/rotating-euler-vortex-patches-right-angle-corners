import VortexM2.FivePolyP
import VortexM2.FivePolyQ

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

set_option maxHeartbeats 1200000

theorem boundFluxT :
    weight 5 level * PFlux (rho level) ∈ Icc (295126/100000) (295131/100000) := by
  have h := rhoT
  have hp : PFlux (rho level) ∈ Icc (458247/100000) (458250/100000) := by
    unfold PFlux rho
    constructor <;> linarith only [h.1,h.2,pow_le_pow_left₀ (by norm_num) h.1 2,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 2,
      pow_le_pow_left₀ (by norm_num) h.1 3,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 3]
  have hl : 0 ≤ PFlux (rho level) := (by norm_num : (0:ℝ) ≤ 458247/100000).trans hp.1
  exact ⟨le_trans (by norm_num) (mul_le_mul wT.1 hp.1 (by norm_num) (Vertical.wpos _ _).le),
    (mul_le_mul wT.2 hp.2 hl (by norm_num)).trans (by norm_num)⟩

theorem boundFluxR :
    weight 5 roof * PFlux (rho roof) ∈ Icc (156510/100000) (156513/100000) := by
  have h := rhoR
  have hp : PFlux (rho roof) ∈ Icc (489374/100000) (489377/100000) := by
    unfold PFlux rho
    constructor <;> linarith only [h.1,h.2,pow_le_pow_left₀ (by norm_num) h.1 2,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 2,
      pow_le_pow_left₀ (by norm_num) h.1 3,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 3]
  have hl : 0 ≤ PFlux (rho roof) := (by norm_num : (0:ℝ) ≤ 489374/100000).trans hp.1
  exact ⟨le_trans (by norm_num) (mul_le_mul wR.1 hp.1 (by norm_num) (Vertical.wpos _ _).le),
    (mul_le_mul wR.2 hp.2 hl (by norm_num)).trans (by norm_num)⟩

theorem boundFlux0 : p₀ ≤ mass 0 level (kernelU Real.pi) := by
  apply le_trans _ (integralFlux le_rfl inside.1.le)
  rw [show weight 5 0 = 1 by simp [weight],show rho 0 = 1 by simp [rho]]
  have h0 : PFlux 1 = 4055464/1000000 := by norm_num [PFlux]
  rw [h0,p₀]
  linarith only [boundFluxT.2]

theorem boundFlux1 : p₁ ≤ mass level roof (kernelU Real.pi) := by
  apply le_trans _ (integralFlux inside.1.le inside.2.le)
  unfold p₁
  linarith only [boundFluxT.1,boundFluxR.2]

theorem boundGradT :
    weight 5 level * PGrad (rho level) ∈ Icc (14677/100000) (14680/100000) := by
  have h := rhoT
  have hp : PGrad (rho level) ∈ Icc (22790/100000) (22793/100000) := by
    unfold PGrad rho
    constructor <;> linarith only [h.1,h.2,pow_le_pow_left₀ (by norm_num) h.1 2,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 2,
      pow_le_pow_left₀ (by norm_num) h.1 3,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 3,
      pow_le_pow_left₀ (by norm_num) h.1 4,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 4]
  have hl : 0 ≤ PGrad (rho level) := (by norm_num : (0:ℝ) ≤ 22790/100000).trans hp.1
  exact ⟨le_trans (by norm_num) (mul_le_mul wT.1 hp.1 (by norm_num) (Vertical.wpos _ _).le),
    (mul_le_mul wT.2 hp.2 hl (by norm_num)).trans (by norm_num)⟩

theorem boundGradR :
    weight 5 roof * PGrad (rho roof) ∈ Icc (2042/100000) (2045/100000) := by
  have h := rhoR
  have hp : PGrad (rho roof) ∈ Icc (6388/100000) (6391/100000) := by
    unfold PGrad rho
    constructor <;> linarith only [h.1,h.2,pow_le_pow_left₀ (by norm_num) h.1 2,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 2,
      pow_le_pow_left₀ (by norm_num) h.1 3,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 3,
      pow_le_pow_left₀ (by norm_num) h.1 4,
      pow_le_pow_left₀ (Real.exp_pos _).le h.2 4]
  have hl : 0 ≤ PGrad (rho roof) := (by norm_num : (0:ℝ) ≤ 6388/100000).trans hp.1
  exact ⟨le_trans (by norm_num) (mul_le_mul wR.1 hp.1 (by norm_num) (Vertical.wpos _ _).le),
    (mul_le_mul wR.2 hp.2 hl (by norm_num)).trans (by norm_num)⟩

theorem boundGrad0 : q₀ ≤ mass 0 level tilt := by
  apply le_trans _ (integralGrad le_rfl inside.1.le)
  rw [show weight 5 0 = 1 by simp [weight],show rho 0 = 1 by simp [rho]]
  have h0 : PGrad 1 = 237130/1000000 := by norm_num [PGrad]
  rw [h0,q₀]
  linarith only [boundGradT.2]

theorem boundGrad1 : q₁ ≤ mass level roof tilt := by
  apply le_trans _ (integralGrad inside.1.le inside.2.le)
  unfold q₁
  linarith only [boundGradT.1,boundGradR.2]

theorem low_inputs : Inputs 0 level 0 p₀ q₀ :=
  ⟨⟨le_rfl,inside.1.le,.inl le_rfl⟩,⟨le_rfl,inside.1.le,.inl inside.2.le⟩,
    no_lift,boundFlux0,boundGrad0⟩

theorem high_inputs : Inputs level roof rise p₁ q₁ :=
  ⟨⟨inside.1.le,inside.2.le,.inr le_rfl⟩,⟨inside.1.le,inside.2.le,.inl le_rfl⟩,
    lift_le,boundFlux1,boundGrad1⟩

theorem five_of_score (h : ScoreBound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 5 G Ω ∧ 1/4 < Ω :=
  five_of_rectangles (boxes_of_score low_inputs high_inputs h)

#print axioms five_of_score

end
end VortexM2.Five
