import VortexM2.PanelTraceBroadLift

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ}


def floorIndex (k : ℕ) := 16+32*k
def cap (k : ℕ) : ℝ := 2^(70+64*k)
def samples (k : ℕ) := 128+64*k

theorem angle_tier (hl : L ≤ 9+20*(k:ℝ)) : (1:ℝ)/2^floorIndex k ≤ Limit.angle L := by
  have hh : Real.exp (L-1) ≤ (2:ℝ)^floorIndex k := by
    refine (Real.exp_le_exp.mpr (by linarith only [hl] : L-1 ≤ 8+20*(k:ℝ))).trans ?_
    rw [show (8:ℝ)+20*(k:ℝ) = (↑(8+20*k:ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one (8+20*k)).trans ?_
    rw [floorIndex,pow_add,pow_add,pow_mul,pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (by positivity) (by positivity)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div₀ Real.pi_pos.le (by linarith only [Real.pi_gt_three]) (Real.exp_pos _) hh

theorem tier_bound (hd : d ∈ Ioc 0 Real.pi) (hl : 1/2^floorIndex k ≤ d)
    (hz : ‖Z-d‖ ≤ window d) (hv : ‖Y‖ ≤ 2^36) : ‖Y/Z^2‖ ≤ cap k := by
  have hp : (1:ℝ)/2^(floorIndex k+1) ≤ ‖Z‖ := by
    rw [pow_succ,← div_div]
    linarith only [hl,(window_abs hd hz).1]
  rw [norm_div,norm_pow]
  refine (div_le_div₀ (by positivity : (0:ℝ) ≤ 2^36) hv (by positivity)
    (pow_le_pow_left₀ (by positivity) hp 2)).trans_eq ?_
  rw [div_pow,one_pow,one_div,div_inv_eq_mul,← pow_mul,← pow_add,cap]
  congr 1
  unfold floorIndex
  omega

theorem tier_error (k : ℕ) : 8*cap k/2^samples k = 1/2^55 := by
  unfold cap samples
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_add,
    show 128+64*k = 3+(70+64*k)+55 by omega,pow_add (2:ℝ) (3+(70+64*k)) 55]
  field_simp

end
end VortexM2.PanelTrace
