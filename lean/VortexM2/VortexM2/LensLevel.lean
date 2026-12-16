import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def bound (k : ℕ) : ℝ := 2^(31+2*k)

theorem floor (he : L-1 ≤ k*(693/1000:ℝ)) :
    3/2^k ≤ Limit.angle L := by
  have hh : L-1 ≤ Real.log ((2:ℝ)^k) := by
    rw [Real.log_pow]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg _))
  have hv := (Real.le_log_iff_exp_le (by positivity : 0 < (2:ℝ)^k)).mp hh
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div₀ Real.pi_pos.le Real.pi_gt_three.le (Real.exp_pos _) hv

theorem norm_min (hd : d ∈ Ioc 0 Real.pi) (he : 3/2^k ≤ d)
    (hz : ‖Z-d‖ ≤ window d) : 2/2^k ≤ ‖Z‖ := by
  have ha := (abs_le.mp (abs_norm_sub_norm_le Z (d:ℂ))).1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd.1] at ha
  have hu : 2/(2:ℝ)^k ≤ 2/3*d := (by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/3))
    exact le_of_eq (by ring))
  linarith only [ha,hz,(window_range hd).1,hu,hd.1]

theorem cost (hz : 2/2^k ≤ ‖Z‖) (hy : ‖Y‖ ≤ 2^36) (hu : 8 ≤ ‖U‖) :
    ‖Y/Z^2/U‖ ≤ bound k := by
  rw [norm_div,norm_div,norm_pow]
  refine (div_le_div₀ (by positivity) (div_le_div₀ (by positivity : (0:ℝ) ≤ 2^36)
    hy (by positivity) (pow_le_pow_left₀ (by positivity) hz 2)) (by norm_num) hu).trans_eq ?_
  rw [bound,pow_add,mul_comm 2 k,pow_mul,div_pow]
  field_simp
  ring

end
end VortexM2.Lens
