import VortexM2.RidgeEngine
import VortexM2.MfoldEnvelope

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}

def mid (d t s y : ℝ) := Real.cosh (t-y) - Real.cos s * Real.cos d

theorem log_lower {x u : ℝ} (hm : 0 < x-u) (hp : 0 < x+u) :
    2*Real.log x - (Real.log (x-u)+Real.log (x+u)) ≥ (u/x)^2 := by
  have hx : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm hp) (sq_pos_of_pos hx))
  rw [Real.log_div (mul_pos hm hp).ne' (sq_pos_of_pos hx).ne', Real.log_mul hm.ne' hp.ne',
    Real.log_pow] at h
  rw [show (x-u)*(x+u)/x^2 - 1 = -(u/x)^2 by field_simp;ring] at h
  norm_num at h
  linarith only [h]

def target (d t s y : ℝ) := Real.exp (-t) * mid d t s y / kernelN s y

theorem lower (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s) (t y : ℝ) :
    0 < kernelN s y ∧ 0 < mid d t s y ∧
    (Real.sin s * Real.sin d / mid d t s y)^2 - 2*Real.log (target d t s y) ≤
      kernelW d t s y := by
  obtain ⟨h1,h2,h3⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hn : 0 < kernelN s y := sub_pos.mpr (h1.trans_le (Real.one_le_cosh _))
  have he : kernelDminus d t s y = mid d t s y - Real.sin s * Real.sin d := by
    rw [kernelDminus,mid,Real.cos_sub]
    ring
  have hf : kernelDplus d t s y = mid d t s y + Real.sin s * Real.sin d := by
    rw [kernelDplus,mid,Real.cos_add]
    ring
  have hm : 0 < kernelDminus d t s y := sub_pos.mpr (h2.trans_le (Real.one_le_cosh _))
  have hp : 0 < kernelDplus d t s y := sub_pos.mpr (h3.trans_le (Real.one_le_cosh _))
  rw [he] at hm
  rw [hf] at hp
  have hx : 0 < mid d t s y := by linarith only [hm,hp]
  refine ⟨hn,hx,?_⟩
  rw [target,Real.log_div (mul_pos (Real.exp_pos _) hx).ne' hn.ne',
    Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp,kernelW,he,hf]
  linarith only [log_lower hm hp]

end
end VortexM2.Ridge
