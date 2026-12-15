import VortexM2.SixPair

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem reciprocal (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (h : u ≤ b-a)
    (hz : 0 ≤ z) : u*(z/b^2) ≤ (1+z/a)-(1+z/b) := by
  have h₀ : a*b ≤ b^2 := by
    rw [pow_two];exact mul_le_mul_of_nonneg_right (by linarith) hb.le
  apply (mul_le_mul h (div_le_div_of_nonneg_left hz (mul_pos ha hb) h₀)
    (div_nonneg hz (sq_nonneg _)) (hu.trans h)).trans_eq
  field_simp
  ring

theorem shift_nonneg : 0 ≤ shift :=
  (by norm_num : (0:ℝ) ≤ 8536/10000).trans shifts.1

theorem shift_gain (hy : 0 < y) (s : ℝ) :
    shift*kernelU Real.pi y + (1+Real.cos s)*mark y ≤ shift*kernelU s y := by
  have h : 1+Real.cos s ≤ kernelN Real.pi y-kernelN s y := by
    rw [kernelN,kernelN,Real.cos_pi]; linarith
  have he := reciprocal (kernelN_angle_pos hy.ne' s) (Barrier.Npi _)
    (by linarith only [Real.neg_one_le_cos s] : 0 ≤ 1+Real.cos s) h
    (Real.sinh_nonneg_iff.mpr hy.le)
  rw [mark,kernelU,kernelU]
  linarith only [mul_le_mul_of_nonneg_left he shift_nonneg]

abbrev source (d t : ℝ) := Source.test 6 d t (height 6 t)
abbrev peak := source Real.pi roof
abbrev probe (d : ℝ) := source d level

def raw (d s y : ℝ) := roof-level + pair d s y -
  Real.log (Real.cosh (roof-y)+Real.cos s) - shift*kernelU s y

theorem raw_eq (d s y : ℝ) :
    peak (s,y) - probe d (s,y) = 2*weighted (raw d s) y := by
  unfold peak probe source Source.test W V weighted raw pair shift
  dsimp only
  rw [Band.top_eq]
  unfold kernelW kernelDminus kernelDplus
  unfold kernelN
  ring

theorem col_int (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t x : ℝ) :
    IntervalIntegrable (fun y => source d t (s,y)) volume 0 x := by
  obtain ⟨a,_,_⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hv : Continuous (fun y => V 6 (s,y)) := (weight_cont 6).mul hU
  have hc := (Reflected.w_cont 6 hd hs t).sub
    ((continuous_const (y := 2*height 6 t)).mul hv)
  exact hc.intervalIntegrable _ _

end
end VortexM2.Six
