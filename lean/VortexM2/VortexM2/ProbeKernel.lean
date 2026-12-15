import VortexM2.ProbeLogs

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev source (d t : ℝ) := Source.test 7 d t (height 7 t)
abbrev peak := source Real.pi roof
abbrev probe (d : ℝ) := source d level

def feeLine (u k y : ℝ) :=
  ((1-u)*value true y + u*value false y) + k*offset y

theorem kernel (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hy : y ∈ Ioo 0 roof)
    (hu : u ∈ Icc 0 1) (ha : u ≤ 1+Real.cos s)
    (hk : 0 ≤ k) (hb : -(Real.cos d*Real.cos s) ≤ k) :
    kernelW Real.pi roof s y - kernelW d level s y - 2*shift*kernelU s y ≤
      2*((1-u)*price true y + u*price false y + k*quad y) := by
  have h₁ := small_logs hd hs ⟨hy.1.le,hy.2.le⟩ hk hb
  have h₂ := large_log (sub_pos.mpr hy.2) hu ha
  have h₃ := weight_gap hy.1 s
  rw [Band.top_eq]
  change _ - (2*level+2*Real.log (kernelN s y) -
    Real.log (kernelN (s-d) (level-y)) - Real.log (kernelN (s+d) (level-y))) - _ ≤ _
  simp only [price,Bool.false_eq_true,if_false,if_true]
  rw [show kernelN s y = Real.cosh y - Real.cos s from rfl]
  linear_combination h₁ + 2*h₂ + 2*h₃

theorem pointwise (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hy : y ∈ Ioo 0 roof)
    (hu : u ∈ Icc 0 1) (ha : u ≤ 1+Real.cos s)
    (hk : 0 ≤ k) (hb : -(Real.cos d*Real.cos s) ≤ k) :
    peak (s,y) - probe d (s,y) ≤ 2*feeLine u k y := by
  have h := mul_le_mul_of_nonneg_left (kernel hd hs hy hu ha hk hb) (Vertical.wpos 7 y).le
  unfold peak probe source Source.test W V feeLine value offset
  dsimp only
  unfold shift at h
  linear_combination h

theorem col_int (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t x : ℝ) :
    IntervalIntegrable (fun y => source d t (s,y)) volume 0 x := by
  obtain ⟨a,_,_⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hv : Continuous (fun y => V 7 (s,y)) := (weight_cont 7).mul hU
  have hc := (Reflected.w_cont 7 hd hs t).sub
    ((continuous_const (y := 2*height 7 t)).mul hv)
  exact hc.intervalIntegrable _ _

end
end VortexM2.Probe
