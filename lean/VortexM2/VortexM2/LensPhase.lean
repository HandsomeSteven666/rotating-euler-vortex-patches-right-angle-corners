import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def radius (L : ℝ) : ℝ := if 17/2 ≤ L then 1/17 else 1/201

theorem radius_le (L : ℝ) : radius L ≤ 1/17 := by unfold radius;split <;> norm_num

theorem late (hl : 17/2 ≤ L) : Limit.angle L ≤ 1/512 := by
  have hp : 1620 ≤ Real.exp (L-1) := by
    have ha := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at ha
    refine le_trans ?_ (Real.exp_le_exp.mpr (show (7:ℕ)*1+1/2 ≤ L-1 by norm_num;linarith only [hl]))
    rw [Real.exp_add,Real.exp_nat_mul]
    exact le_trans (by norm_num) (mul_le_mul
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 7)
      (by linarith only [ha] : 8/5 ≤ Real.exp (1/2)) (by norm_num) (by positivity))
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem phase_step (hl : 1 ≤ L) (hz : ‖Z-L‖ < radius L) :
    ‖PanelTrace.phase Z-Limit.angle L‖ < window (Limit.angle L) := by
  have hd := (Limit.angle_phase hl).1
  have he : PanelTrace.phase Z-Limit.angle L = (Limit.angle L:ℂ)*(Complex.exp ((L:ℂ)-Z)-1) := by
    rw [← phase_real,PanelTrace.phase,PanelTrace.phase,mul_sub,mul_one,mul_assoc,← Complex.exp_add]
    rw [show 1-(L:ℂ)+(L-Z)=1-Z by ring]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have h1 : ‖(L:ℂ)-Z‖ < radius L := by rwa [norm_sub_rev]
  have hh := Complex.norm_exp_sub_one_sub_id_le (show ‖(L:ℂ)-Z‖ ≤ 1 by
    linarith only [h1,radius_le L])
  have h2 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp ((L:ℂ)-Z)-1) ((L:ℂ)-Z) 0
  rw [sub_zero,sub_zero] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  have hv := mul_le_mul_of_nonneg_left (h2.trans (add_le_add hh le_rfl)) hd.le
  refine hv.trans_lt ?_
  unfold radius at h1 h3
  unfold window
  by_cases hl' : 17/2 ≤ L
  · rw [if_pos hl'] at h1 h3
    rw [if_pos (late hl')]
    exact (mul_lt_mul_of_pos_left (by linarith only [h3,h1] :
      ‖(L:ℂ)-Z‖^2 + ‖(L:ℂ)-Z‖ < 1/16) hd).trans_eq (by ring)
  rw [if_neg hl'] at h1 h3
  have hs := mul_lt_mul_of_pos_left (by linarith only [h3,h1] :
    ‖(L:ℂ)-Z‖^2 + ‖(L:ℂ)-Z‖ < 1/200) hd
  split <;> linarith only [hs,hd]

end
end VortexM2.Lens
