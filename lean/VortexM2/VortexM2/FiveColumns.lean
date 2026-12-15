import VortexM2.FiveIncreasing

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev source (d t : ℝ) := Source.test 5 d t (height 5 t)
abbrev peak := source Real.pi roof
abbrev probe (d : ℝ) := source d level

def diff (d s y : ℝ) := peak (s,y) - probe d (s,y)
def vertical (d z s : ℝ) := ∫ y in (0:ℝ)..z, diff d s y

theorem raw_eq (d s y : ℝ) : diff d s y = 2*weight 5 y * raw d s y := by
  unfold diff peak probe source Source.test W V raw pair shift
  dsimp only
  rw [Band.top_eq]
  unfold kernelW kernelDminus kernelDplus kernelN
  ring

theorem col_int (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t a b : ℝ) :
    IntervalIntegrable (fun y => source d t (s,y)) volume a b := by
  obtain ⟨a,_,_⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hv : Continuous (fun y => V 5 (s,y)) := (weight_cont 5).mul hU
  have hc := (Reflected.w_cont 5 hd hs t).sub
    ((continuous_const (y := 2*height 5 t)).mul hv)
  exact hc.intervalIntegrable _ _

theorem diff_int (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s) (a b : ℝ) :
    IntervalIntegrable (diff d s) volume a b :=
  (col_int Arch.full_mem hr roof a b).sub (col_int hd hs level a b)

theorem vert_eq (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (G : ℝ → ℝ) : cols G peak s - cols G (probe d) s = vertical d (G s) s := by
  unfold vertical diff
  rw [intervalIntegral.integral_sub
    (col_int Arch.full_mem hr roof _ _) (col_int hd hs level _ _)]
  rfl

theorem vert_int (hd : d ∈ Icc 0 Real.pi) (hz : 0 ≤ z) : Integrable (vertical d z) phaseMeasure := by
  have hi := (test_int 5 z roof (height 5 roof) Arch.full_mem).sub
    (test_int 5 z level (height 5 level) hd)
  apply hi.integral_prod_left.congr
  filter_upwards with s
  rw [vertical,intervalIntegral.integral_of_le hz]
  rfl

theorem pre_col (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (h : s ≤ d) (hz : z ∈ Icc 0 level) : vertical d z s ≤ 0 := by
  have i : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 z :=
    continuous_const.intervalIntegrable _ _
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hz.1 (diff_int hd hs hr _ _) i (by
    intro y hy
    rw [raw_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (Vertical.wpos _ _).le)
      (front hd hs ⟨hy.1,hy.2.le.trans hz.2⟩ h))
  rwa [intervalIntegral.integral_zero] at hu

end
end VortexM2.Five
