import VortexM2.MotionSize

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

def logPart (d s : ℝ) :=
  let r := radius34
  (4*r+6*r*d+8*r*s) + 2*Real.log (1+5*r*d/|s-d|) +
    2*Real.log (1+5*r*d/(s+d)) + 2*Real.log (1+5*r*d/(2*Real.pi-d-s))

def near (d s : ℝ) := 5*d*logPart d s + 20*radius34*d^2*env d s + 240*radius34*d
def far (d s : ℝ) := radius34*d^2*(800+700*s⁻¹)

theorem cost_near (hm : 2 ≤ m) (h : Move d s t y u z) (he : s ≤ 4*d) (hπ : s < Real.pi) :
    cost m d s t y u z ≤ near d s := by
  have hp := h.hd.1
  have hs := h.hs.1.1
  have h1 : |kernelW d u s z - kernelW d t s y| ≤ logPart d s :=
    near_deltaW_pointwise hp h.hd.2 hs he hπ h.hs.2.1 rp h.htiny h.hypos
  have h2 := local_size hm h.toAt he
  have hn : 0 ≤ env d s := kernelWEnvelope_nonneg _ _ _ _ (by norm_num)
  have hx : s ≤ 33/10 := by linarith [Real.pi_lt_d2]
  unfold cost drift near
  linarith only [near_K hm h,mul_le_mul he h1 (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left h1 hp.le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg rp.le hs.le),
    mul_le_mul_of_nonneg_left he (mul_nonneg (mul_pos rp hp).le hn),
    mul_le_mul_of_nonneg_left hx (mul_pos rp hp).le,mul_pos rp hp]

theorem cost_far (hm : 2 ≤ m) (h : Move d s t y u z) (he : 4*d ≤ s) :
    cost m d s t y u z ≤ far d s := by
  have hp := h.hd.1
  have hs := h.hs.1.1
  obtain ⟨hw,hk⟩ := far_deltaWK_bounds_wide hp he h.hs.1.2 rp small
    h.ht.1 h.ht.2 h.hu.1 h.hy.le h.cap h.hz.le h.htiny h.hypos
  have h1 := mul_le_mul_of_nonneg_left hk hs.le
  have h2 := mul_le_mul_of_nonneg_left (distant_size hm h.toAt he) (mul_nonneg rp.le hs.le)
  rw [show s*(radius34*d*(42*d/s^2+13*d+9*d/s) +
      radius34*s*(552*d^2/s^3+23*d^2/s^2)) =
      radius34*d^2*(594*s⁻¹+13*s+32) by field_simp; ring] at h1
  rw [show radius34*s*(d^2*(120+65/s)) = radius34*d^2*(120*s+65) by field_simp; ring] at h2
  have hx : s ≤ 33/10 := by linarith [h.hs.1.2,Real.pi_lt_d2]
  have hr := mul_nonneg rp.le (sq_nonneg d)
  unfold cost drift far
  simp only [div_eq_mul_inv] at hw
  linarith only [far_K hm h,h1,h2,mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_left hx hr,hr,mul_nonneg hr (inv_pos.mpr hs).le]

end
end VortexM2.Motion
