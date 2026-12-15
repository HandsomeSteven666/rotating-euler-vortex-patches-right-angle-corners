import VortexM2.AnglePoisson
import VortexM2.AnglePair
import VortexM2.LayerIntegral

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

def formula (n m : ℕ) (d t b r y : ℝ) :=
  weight m y * (pairSum (fold n) r d t y - 2*b*(2*Real.pi - mass y r))

theorem section_error (n m : ℕ) (b : ℝ) (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi)
    (ht : t ∈ Icc 0 (9/5)) (hy : y ∈ Ioc 0 (9/5)) (hne : t ≠ y) :
    |(∫ s in r..Real.pi, test m d t b (s,y)) - formula n m d t b r y| ≤ 4*fee n := by
  have hi := (kernelW_angle_continuous d t y hy.1 hne).intervalIntegrable (μ := volume) r Real.pi
  have hj := ((kernelU_angle_continuous hy.1).intervalIntegrable (μ := volume) r Real.pi).const_mul (2*b)
  have he : (fun s => test m d t b (s,y)) =
      fun s => weight m y * (kernelW d t s y - 2*b*kernelU s y) := by
    funext s
    simp only [Source.test,W,V]
    ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,log_pair r d t hy.1 hne,mass_total r hy.1,
    formula,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (wpos _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le m hy.1.le)).trans
    (pair_error n hr hd ht hy hne)

theorem horizontal_error (n m : ℕ) (b : ℝ) (hg : Monotone G) (hd : d ∈ Icc 0 Real.pi)
    (ht : t ∈ Icc 0 (9/5)) (hy : y ∈ Ioc 0 (9/5)) (hne : t ≠ y) :
    |horiz G (test m d t b) y - formula n m d t b (cutHeight G y) y| ≤ 4*fee n :=
  section_error n m b (layer_cut m hg t y).1 hd ht hy hne

theorem budget : 4*fee 48 ≤ 1/10^21 := by
  unfold fee
  linarith only [Real.pi_lt_d2]

#print axioms horizontal_error

end
end VortexM2.Angle
