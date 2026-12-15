import VortexM2.CeilingMiddle

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def W (d : ℝ) := Real.log ((1/4)/(2*d))

theorem W_min (hd : d ∈ Zone) : 5/2 ≤ W d := by
  have hp := hd.1
  have he : Real.exp (1/2) ≤ 5/3 := by
    have h := Real.exp_bound' (x := (1/2:ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (1/4)/(2*d))).mpr
  refine le_trans (b := 25/2) ?_ ((le_div_iff₀ (by positivity)).mpr (by linarith [hd.2]))
  rw [show (5/2:ℝ) = (2:ℕ)*1+1/2 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _) he
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem W_extra (hd : d ∈ Zone) (hu : d ≤ 1/200) : 3 ≤ W d := by
  have hp := hd.1
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (1/4)/(2*d))).mpr
  refine le_trans (b := 25) ?_ ((le_div_iff₀ (by positivity)).mpr (by linarith))
  rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _).trans (by norm_num)

theorem W_shift (hd : d ∈ Zone) : endpointWeight d ≤ W d + 43/10 := by
  have he : Real.log (8*Real.pi) ≤ 33/10 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [show (33/10:ℝ) = (3:ℕ)*1+3/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) Tip.exp1 3)
      (Real.add_one_le_exp _) (by norm_num) (by positivity))
    linarith only [Real.pi_lt_d2]
  have hp := hd.1
  have hx : Real.log (Real.pi/d) = Real.log (8*Real.pi) + W d := by
    unfold W
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  unfold endpointWeight
  linarith only [he,hx]

theorem payment (hd : d ∈ Zone) :
    1/40*(d*endpointWeight d)*(4*Real.pi) ≤
    (159/100*W d-6475/10000)*old d-679/375*d := by
  have hp := hd.1
  have ht := W_min hd
  have hc : 0 ≤ 159/100*W d-6475/10000 := by linarith
  have ha : 1/40*(d*endpointWeight d)*(4*Real.pi) ≤ 315/1000*d*(W d+43/10) := by
    linarith only [mul_le_mul_of_nonneg_left (W_shift hd) hp.le,
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (scale_pos (phase hd)).le,
      scale_pos (phase hd)]
  rcases le_or_gt d (1/200) with h|h
  · linarith only [ha,mul_le_mul_of_nonneg_left (zone_box hd).1 hc,
      mul_le_mul_of_nonneg_right (W_extra hd h) hp.le,hp]
  linarith only [ha,mul_le_mul_of_nonneg_left (zone_floor hd h.le) hc,
    mul_le_mul_of_nonneg_right ht hp.le,hp]

end
end VortexM2.Ceiling
