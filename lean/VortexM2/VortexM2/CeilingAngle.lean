import VortexM2.CeilingProduct
import VortexM2.CeilingDerivative

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def turn (v d s : ℝ) := 2*Real.log (kernelN s v) -
  (Real.log (kernelN (s-d) v)+Real.log (kernelN (s+d) v))

theorem turn_log (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (v : ℝ) :
    0 < pair s d v ∧
    turn v d s = 2*Real.log (kernelN s v) - Real.log (pair s d v) := by
  obtain ⟨_,hm,hp⟩ := regular_cos_angles ⟨hd.1.le,hd.2⟩ hs.1 hs.2.1 hs.2.2
  have h1 : 0 < kernelN (s-d) v := sub_pos.mpr (hm.trans_le (Real.one_le_cosh _))
  have h2 : 0 < kernelN (s+d) v := sub_pos.mpr (hp.trans_le (Real.one_le_cosh _))
  refine ⟨mul_pos h2 h1,?_⟩
  rw [turn,pair,Real.log_mul h2.ne' h1.ne',add_comm]

theorem inward (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (h : 2*gap s ≤ gap d)
    (v : ℝ) : turn v d s ≤ 0 := by
  have he := Real.log_le_log (pow_pos (rate_den hs.1 v) 2) (folded h v)
  rw [Real.log_pow] at he
  rw [(turn_log hd hs v).2]
  push_cast at he
  exact sub_nonpos.mpr he

theorem outward (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (h : gap d ≤ 2*gap s)
    (v : ℝ) : turn v d s ≤ turn 0 d s := by
  obtain ⟨hp,he⟩ := turn_log hd hs v
  obtain ⟨hq,hf⟩ := turn_log hd hs 0
  have hu := Real.log_le_log (mul_pos hq (pow_pos (rate_den hs.1 v) 2)) (spread h v)
  rw [Real.log_mul hq.ne' (pow_pos (rate_den hs.1 v) 2).ne',
    Real.log_mul hp.ne' (pow_pos (rate_den hs.1 0) 2).ne',Real.log_pow,Real.log_pow] at hu
  push_cast at hu
  linarith only [hu,he,hf]

theorem angle_drop (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi)
    (h : gap d ≤ 2*gap s) : weight 2 (old s) ≤ 1/(1+d/2) := by
  have hp := hd.1
  have ha : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hp).le,by linarith [hd.2]⟩
  have hh : 2*gap (d/2) ≤ gap d := by
    have h1 := Real.cos_two_mul (d/2)
    rw [show 2*(d/2) = d by ring] at h1
    have h0 := Real.cos_nonneg_of_mem_Icc (show d/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [hd.2],by linarith [hd.2]⟩)
    unfold gap
    linarith only [h1,mul_le_mul_of_nonneg_left (Real.cos_le_one (d/2)) h0]
  have he : d/2 ≤ s := by
    by_contra! hl
    have hf := Real.strictAntiOn_cos (show s ∈ Icc 0 Real.pi from ⟨hs.1.le,hs.2⟩) ha hl
    unfold gap at h hh
    linarith only [hh,h,hf]
  have hx : d/2 ≤ old s := (le_min he (by linarith [hd.2] : d/2 ≤ Real.pi/2)).trans (minimum hs)
  rw [weight_two,Real.exp_neg,one_div]
  exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp (old s),hx])

end
end VortexM2.Ceiling
