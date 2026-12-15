import VortexM2.TailPole

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def rate (m : ℕ) := 2/(m:ℝ)
def coeff (m : ℕ) (d t : ℝ) := 2*Pivot.gap m d t + (1-rate m)*sqPart d t
def mass (m : ℕ) (s y : ℝ) := weight m y * kernelU s y
def diff (m : ℕ) (s y : ℝ) := weight m y * (kernelUy s y - rate m*kernelU s y)
def model (m : ℕ) (d t s y : ℝ) := coeff m d t*mass m s y - sqPart d t*diff m s y

theorem raw (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s)
    (hn : 0 < kernelN s y) (hy : 0 ≤ y)
    (hr : ‖step d t‖ * ‖pole s y‖ ≤ 3/5) :
    |weight m y * K m d t s y - d^2 * model m d t s y| ≤ drift d t s y := by
  have he : |kernelW d t s y - (2*(step d t).re*kernelU s y +
      2*(step d t ^ 2).re*(pole s y ^ 2).re)| ≤ drift d t s y := by
    rw [pair (Ioc_subset_Icc_self hd) hs,neg_step,← pole_re hn]
    convert pair_bound hr using 1
    ring
  rw [gap hm hd.1,square hd.1,mul_right_comm (2:ℝ) (d^2 * sqPart d t),pole_sq hn] at he
  refine le_trans ?_ ((mul_le_of_le_one_left (abs_nonneg _) (weight_le m hy)).trans he)
  conv_rhs => rw [← abs_of_pos (show 0 < weight m y from Real.exp_pos _),← abs_mul]
  exact le_of_eq (congrArg abs (by unfold K model coeff mass diff;ring))

theorem point (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Icc 0 (5*d))
    (hs : Regular d s) (hx : 64*d ≤ s) (hy : y ∈ Icc 0 (5*s)) :
    5*s * |weight m y * K m d t s y - d^2 * model m d t s y| ≤ 450000*d^3*(s^2)⁻¹ := by
  have hp := hs.1.1
  have h0 := hd.1
  have g : Limit.RaySource s y := ⟨hs.1,hy.1,hy.2⟩
  have hc : ‖step d t‖ * ‖pole s y‖ ≤ 30*d/s :=
    (mul_le_mul (step_size hd.1 ht) (Limit.pole_long g) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have he := raw (t:=t) hm hd hs g.npos hy.1 (hc.trans (by
    rw [div_le_iff₀ hp]; linarith only [hx,h0]))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5*s)).trans ?_
  unfold drift
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hc 3) (by norm_num : (0:ℝ) ≤ 10/3))
    (by positivity : 0 ≤ 5*s)).trans_eq ?_
  field_simp
  ring

end
end VortexM2.Tail
