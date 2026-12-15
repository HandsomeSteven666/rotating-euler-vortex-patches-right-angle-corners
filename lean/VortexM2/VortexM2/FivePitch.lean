import VortexM2.FiveDigits

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

abbrev pitch : ℝ := Real.pi/24
abbrev scale : ℝ := 1000000000

theorem pitch_pos : 0 < pitch := by unfold pitch; positivity

theorem pitch_upper : pitch ≤ 131/1000 := by
  unfold pitch
  linarith only [Real.pi_lt_d4]

theorem pitch_lower : 130899/1000000 ≤ pitch := by
  unfold pitch
  linarith only [Real.pi_gt_d6]

theorem pitch_precise : pitch ≤ 130900/1000000 := by
  unfold pitch
  linarith only [Real.pi_lt_d6]

theorem cos_pos (hx : x ∈ Icc 0 (Real.pi/2)) : 0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩

theorem root_bound (hx : 0 ≤ x) (_hl : 0 ≤ a) (hu : 0 ≤ b) (ha : a^2 ≤ x^2)
    (hb : x^2 ≤ b^2) : x ∈ Icc a b := by
  constructor <;> nlinarith

theorem double_cos :
    Real.cos (2*pitch) ∈ Icc (9659258262/10000000000) (9659258264/10000000000) := by
  have h : Real.cos (4*pitch) ∈ Icc (8660254037/10000000000) (8660254038/10000000000) := by
    have h := Real.cos_two_mul (4*pitch)
    rw [show 2*(4*pitch) = Real.pi/3 by unfold pitch; ring,Real.cos_pi_div_three] at h
    apply root_bound (cos_pos (by unfold pitch; constructor <;> linarith [Real.pi_pos]))
      (by norm_num) (by norm_num) <;> linarith only [h]
  have hh := Real.cos_two_mul (2*pitch)
  rw [show 2*(2*pitch) = 4*pitch by ring] at hh
  apply root_bound (cos_pos (by unfold pitch; constructor <;> linarith [Real.pi_pos]))
    (by norm_num) (by norm_num) <;> linarith only [h.1,h.2,hh]

abbrev cosine : ℝ := 991444861/scale
abbrev sine : ℝ := 130526192/scale

theorem pitch_angles :
    |Real.cos pitch-cosine| ≤ 1/scale ∧ |Real.sin pitch-sine| ≤ 1/scale := by
  have hh := Real.cos_two_mul pitch
  have h := double_cos
  have hc : 0 ≤ Real.cos pitch :=
    cos_pos (by unfold pitch; constructor <;> linarith [Real.pi_pos])
  have hs : 0 ≤ Real.sin pitch := Real.sin_nonneg_of_nonneg_of_le_pi pitch_pos.le
    (by unfold pitch; linarith [Real.pi_pos])
  simp only [abs_le,cosine,sine,scale] at h ⊢
  constructor
  · have hu := root_bound (a := 991444860/1000000000) (b := 991444862/1000000000)
      hc (by norm_num) (by norm_num) (by linarith only [h.1,hh]) (by linarith only [h.2,hh])
    constructor <;> linarith only [hu.1,hu.2]
  have he := Real.sin_sq_add_cos_sq pitch
  have hu := root_bound (a := 130526191/1000000000) (b := 130526193/1000000000)
    hs (by norm_num) (by norm_num) (by linarith only [h.2,hh,he]) (by linarith only [h.1,hh,he])
  constructor <;> linarith only [hu.1,hu.2]

end
end VortexM2.Five
