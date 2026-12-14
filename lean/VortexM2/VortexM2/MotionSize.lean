import VortexM2.MotionKernel

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

def amp (m : ℕ) (d s t y : ℝ) := s*|K m d t s y| + d*|kernelW d t s y|
def drift (m : ℕ) (d s t y u z : ℝ) :=
  s*|K m d u s z-K m d t s y| + d*|kernelW d u s z-kernelW d t s y|
def cost (m : ℕ) (d s t y u z : ℝ) :=
  drift m d s t y u z + radius34*s*amp m d s t y

theorem local_size (hm : 2 ≤ m) (h : At d s t y) (he : s ≤ 4*d) :
    amp m d s t y ≤ 5*d*env d s + 48*d := by
  have hp := h.hd.1
  have hs := h.hs.1.1
  have hW : |kernelW d t s y| ≤ env d s :=
    kernelW_abs_le_envelope ⟨hp.le,h.hd.2⟩ h.hs.1 h.hs.2.1 h.hs.2.2
      (by norm_num) (by rw [abs_of_nonneg h.ht.1]; exact h.top) h.hy.le h.cap
  have hj := abs_sub (kernelW d t s y) (2*height m t*kernelU s y)
  rw [abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)] at hj
  have hi := mul_le_mul (h_range hm h.ht) (ub h.hs.1 h.hy)
    (mul_nonneg hs.le (abs_nonneg _)) (by positivity)
  unfold amp K
  linarith only [mul_le_mul_of_nonneg_left hj hs.le,hi,
    mul_le_mul he hW (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_left hW hp.le]

theorem distant_size (hm : 2 ≤ m) (h : At d s t y) (he : 4*d ≤ s) :
    amp m d s t y ≤ d^2*(120+65/s) := by
  have hp := h.hd.1
  have hs := h.hs.1.1
  obtain ⟨_,hw,hk⟩ := far_baseline_WK_bounds_wide hp he h.hs.1.2 h.ht.1 h.ht.2 h.hy.le h.cap
  have hj := abs_sub (kernelCorrected d t s y) (2*change m t*kernelU s y)
  rw [show kernelCorrected d t s y - 2*change m t*kernelU s y = K m d t s y by
      unfold K change kernelCorrected; ring,abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)] at hj
  have hi := mul_le_mul (gap hm h.ht) (ub h.hs.1 h.hy)
    (mul_nonneg hs.le (abs_nonneg _)) (by positivity)
  have h' := mul_le_mul_of_nonneg_left hk hs.le
  rw [show s*(d^2*(45/s^2+12+8/s))=d^2*(45/s+12*s+8) by field_simp; ring] at h'
  unfold amp
  simp only [div_eq_mul_inv] at h' hw ⊢
  linarith only [mul_le_mul_of_nonneg_left hj hs.le,hi,h',
    mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_right (h.hs.1.2.trans Real.pi_lt_d2.le) (sq_nonneg d),sq_nonneg d]

theorem size_all (hm : 2 ≤ m) (h : At d s t y) :
    amp m d s t y ≤ d*(5*env d s+150) := by
  have hp := h.hd.1
  rcases le_total s (4*d) with he|he
  · linarith only [local_size hm h he,hp]
  apply (distant_size hm h he).trans
  have hn : 0 ≤ env d s := kernelWEnvelope_nonneg _ _ _ _ (by norm_num)
  have h1 : d/s ≤ 1/4 := (div_le_iff₀ h.hs.1.1).mpr (by linarith)
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [hn,h1,he,h.hs.1.2,Real.pi_lt_d2]

end
end VortexM2.Motion
