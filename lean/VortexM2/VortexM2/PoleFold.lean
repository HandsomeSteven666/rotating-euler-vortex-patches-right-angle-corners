import VortexM2.PoleWave
import VortexM2.AngleResidual

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem antitone : Antitone density := by
  intro a b h
  exact Vertical.wanti (by decide : 1 ≤ 4) (Angle.graph_mono Arc.shape4 h)

theorem integrable (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => density s*turn 0 d s) phaseMeasure := by
  have hi := (zero_turn hd).1
  apply hi.norm.mono' ((antitone.measurable.aestronglyMeasurable).mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc 0 Real.pi) measurableSet_Ioc] with s hs
  have ha : |density s| ≤ 1 :=
    (abs_of_pos (Vertical.wpos 4 (center s))).le.trans (weight_le 4 (Arc.box Arc.shape4 hs).1)
  rw [Pi.mul_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

def diff (x : ℝ) := heavy (1-x/2)-light (x/2)
def pay (x : ℝ) := 4*(Real.log x-242/1000+205/1000*x^2)*diff x

theorem log_pi : -(242/1000) ≤ Real.log (Real.pi/4) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 242/1000) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact le_trans (b := 4/(31415/10000)) (by
    rw [inv_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4]))
    (by linarith)

theorem pair_pay (hx : x ∈ Ioc 0 1) :
    pay x ≤ density (x*(Real.pi/2))*turn 0 Real.pi (x*(Real.pi/2)) +
      density (Real.pi-x*(Real.pi/2))*turn 0 Real.pi (Real.pi-x*(Real.pi/2)) := by
  let s := x*(Real.pi/2)
  have hp := hx.1
  have pp := Real.pi_pos
  have hs : s ∈ Ioc 0 (Real.pi/2) := ⟨by unfold s; positivity,
    mul_le_of_le_one_left (by positivity) hx.2⟩
  have ha := (weight_bounds (s := s) ⟨hs.1,by linarith [hs.2]⟩).2
  have hb := (weight_bounds (s := Real.pi-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩).1
  rw [show coord s = 1-x/2 by unfold coord s; field_simp; ring] at ha
  rw [show coord (Real.pi-s) = x/2 by unfold coord s; field_simp; ring] at hb
  have he : density s - density (Real.pi-s) ≤ diff x := sub_le_sub ha hb
  have h0 := sub_nonneg.mpr (antitone (by linarith [hs.2] : s ≤ Real.pi-s))
  have hw : 4*(Real.log x-242/1000+205/1000*x^2) ≤ turn 0 Real.pi s := by
    apply le_trans _ (wave_lo hs)
    rw [show s/2 = x*(Real.pi/4) by unfold s; ring,Real.log_mul hp.ne' (by positivity),mul_pow]
    have hh : 205/1000 ≤ (Real.pi/4)^2/3 := by nlinarith [Real.pi_gt_d4]
    linarith only [log_pi,mul_le_mul_of_nonneg_left hh (sq_nonneg x)]
  have hn : 4*(Real.log x-242/1000+205/1000*x^2) ≤ 0 := by
    linarith only [Real.log_nonpos hp.le hx.2,pow_le_pow_left₀ hp.le hx.2 2]
  rw [reflect,pay]
  exact (mul_le_mul_of_nonpos_left he hn).trans ((mul_le_mul_of_nonneg_right hw h0).trans_eq
    (by unfold s; ring))

end
end VortexM2.Pole
