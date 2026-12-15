import VortexM2.ProbeOffset

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem small_logs (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hy : y ∈ Icc 0 roof)
    (hk : 0 ≤ k) (hb : -(Real.cos d*Real.cos s) ≤ k) :
    Real.log (kernelN (s-d) (level-y))+Real.log (kernelN (s+d) (level-y)) ≤
      2*Real.log (Real.cosh (y-level)) + 2*k*quad y := by
  obtain ⟨_,ha,hc⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hl : 0 < kernelN (s-d) (level-y) := sub_pos.mpr (ha.trans_le (Real.one_le_cosh _))
  have hr : 0 < kernelN (s+d) (level-y) := sub_pos.mpr (hc.trans_le (Real.one_le_cosh _))
  have h₁ := Arch.log_line hl (Real.cosh_pos (y-level))
  have h₂ := Arch.log_line hr (Real.cosh_pos (y-level))
  have h₃ := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (Real.cosh_pos _)).mp (sec_bound hy)) hk
  have he : kernelN (s-d) (level-y)+kernelN (s+d) (level-y) ≤
      2*Real.cosh (y-level)+2*k := by
    rw [kernelN,kernelN,Real.cos_sub,Real.cos_add,← Real.cosh_neg (level-y),neg_sub]
    linarith only [hb]
  apply le_of_mul_le_mul_right _ (Real.cosh_pos (y-level))
  linarith only [h₁,h₂,h₃,he]

theorem large_log (hv : 0 < v) (hu : u ∈ Icc 0 1) (hs : u ≤ 1+Real.cos s) :
    Real.log (kernelN 0 v) + u*(v-Real.log 2-Real.log (kernelN 0 v)) ≤
      Real.log (Real.cosh v+Real.cos s) := by
  have hh : v-Real.log 2 ≤ Real.log (Real.cosh v) := by
    rw [show v-Real.log 2 = Real.log (Real.exp v/2) by
      rw [Real.log_div (Real.exp_pos v).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]]
    apply Real.log_le_log (by positivity)
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-v)]
  have h := Arch.cutback_le hv hu hs
  unfold Arch.cutback at h
  linarith only [h,mul_le_mul_of_nonneg_left hh hu.1]

theorem weight_gap (hy : 0 < y) (s : ℝ) :
    shift*kernelU Real.pi y ≤ shift*kernelU s y :=
  mul_le_mul_of_nonneg_left (Arch.U_min _ hy)
    ((by norm_num : (0:ℝ) ≤ 1195/1000).trans shifts.1)

end
end VortexM2.Probe
