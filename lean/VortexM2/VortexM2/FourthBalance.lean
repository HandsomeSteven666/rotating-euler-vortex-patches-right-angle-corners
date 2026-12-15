import VortexM2.FourthProbe

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem suffix_integral (d r : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    Band.tail r t y d = 4*(Real.pi-r)*min t y +
      2*(corr 0 r (0-y) - corr d r (t-y)) := by
  have hi := (kernelW_angle_continuous d t y hy hne).intervalIntegrable (μ := volume)
  have hh := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r Real.pi)
  rw [kernelW_angle_mean _ _ _ hy hne,prefix_integral _ _ hy hne] at hh
  unfold Band.tail
  linarith only [hh]

def balance (a b y r : ℝ) :=
  2*(Real.pi-r)*(y-min low y-min high y) + corr a r (low-y) + corr b r (high-y) -
    corr Real.pi r (roof-y) - corr 0 r (0-y)

def chargeAt (G : ℝ → ℝ) (a b y : ℝ) :=
  layer 4 G roof Real.pi y - (layer 4 G low a y + layer 4 G high b y)

theorem exact_layer (hg : Monotone G) (hy : y ∈ Ioo 0 roof) (hl : low ≠ y)
    (hh : high ≠ y) (a b : ℝ) :
    chargeAt G a b y = 2 * (weight 4 y * balance a b y (cutHeight G y)) := by
  unfold chargeAt balance
  rw [(layer_cut 4 hg roof y).2,(layer_cut 4 hg low y).2,(layer_cut 4 hg high y).2,
    suffix_integral _ _ hy.1 hy.2.ne',suffix_integral _ _ hy.1 hl,
    suffix_integral _ _ hy.1 hh,min_eq_right hy.2.le]
  ring

theorem aggregate (hg : G ∈ profiles) (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) :
    Integrable (chargeAt G a b) (heightMeasure roof) ∧
      potential 4 G Real.pi roof - (potential 4 G a low + potential 4 G b high) =
        1/(4*Real.pi)*(∫ y, chargeAt G a b y ∂heightMeasure roof) := by
  obtain ⟨hi,he⟩ := layer_integral 4 cone hg (by norm_num [roof] : 0 ≤ roof) Arch.full_mem
  obtain ⟨hj,he'⟩ := layer_integral 4 cone hg (by norm_num [low] : 0 ≤ low) ha
  obtain ⟨hk,he''⟩ := layer_integral 4 cone hg (by norm_num [high] : 0 ≤ high) hb
  refine ⟨hi.sub (hj.add hk),?_⟩
  unfold chargeAt
  rw [he,he',he'',integral_sub hi
    (show Integrable (fun y => layer 4 G low a y + layer 4 G high b y) (heightMeasure roof)
      from hj.add hk),integral_add hj hk]
  ring

end
end VortexM2.Fourth
