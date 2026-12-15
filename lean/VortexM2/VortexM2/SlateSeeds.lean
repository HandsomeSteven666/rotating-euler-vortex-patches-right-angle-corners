import VortexM2.SlateEngine
import VortexM2.MeshFinite
import VortexM2.FiveCycle

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem sine_step (i : ℕ) (hi : i < 96) :
    Five.stepOK (sineInt i) (sineInt (i+24)) (sineInt (i+2)) (sineInt (i+2+24)) := by
  have h : ∀ j : Fin 96, Five.stepOK (sineInt j.val) (sineInt (j.val+24))
      (sineInt (j.val+2)) (sineInt (j.val+2+24)) := by decide +kernel
  exact h ⟨i,hi⟩

theorem half_seed :
    |Five.scale*Real.sin pitch - 65403129| ≤ 8 ∧
    |Five.scale*Real.cos pitch - 997858923| ≤ 8 := by
  have h := Real.cos_two_mul pitch
  rw [show 2*pitch = Five.pitch by unfold pitch Five.pitch;ring] at h
  have hc := Five.cos_pos (show pitch ∈ Icc 0 (Real.pi/2) by
    unfold pitch;constructor <;> linarith [Real.pi_pos])
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hp.le (by unfold pitch;linarith [Real.pi_pos])
  have he := Real.sin_sq_add_cos_sq pitch
  have ha := Five.pitch_angles.1
  simp only [abs_le,Five.cosine,Five.scale] at ha ⊢
  constructor
  · have hu := Five.root_bound (a := 65403121/1000000000) (b := 65403137/1000000000)
      hs (by norm_num) (by norm_num) (by linarith only [ha.1,ha.2,h,he])
        (by linarith only [ha.1,ha.2,h,he])
    constructor <;> linarith only [hu.1,hu.2]
  have hu := Five.root_bound (a := 997858915/1000000000) (b := 997858931/1000000000)
    hc (by norm_num) (by norm_num) (by linarith only [ha.1,h]) (by linarith only [ha.2,h])
  constructor <;> linarith only [hu.1,hu.2]

theorem seed (i : ℕ) (hi : i < 2) :
    |Five.scale*Real.sin (node i) - sineInt i| ≤ Five.budget 2 ∧
    |Five.scale*Real.cos (node i) - sineInt (i+24)| ≤ Five.budget 2 := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show sineInt 0 = 0 by decide +kernel,show sineInt (0+24) = 1000000000 by decide +kernel]
    norm_num [Five.budget,Five.scale]
  rw [show node 1 = pitch by simp [node],show sineInt 1 = 65403129 by decide +kernel,
      show sineInt (1+24) = 997858923 by decide +kernel]
  push_cast
  exact ⟨half_seed.1.trans (by norm_num [Five.budget]),half_seed.2.trans (by norm_num [Five.budget])⟩

end
end VortexM2.Slate
