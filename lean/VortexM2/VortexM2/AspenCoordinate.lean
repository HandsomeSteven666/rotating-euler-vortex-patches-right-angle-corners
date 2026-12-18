import VortexM2.AspenSound

open Filter Set
namespace VortexM2.Aspen
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (angle)

def tail (t : ℝ) := t ∈ Icc (128:ℝ) 192
def coord (t : ℝ) := (t-161-Real.log 2)/34
def remainder (t : ℝ) := -Real.log (1-Real.exp (-t)/2)

theorem coord_mem (ht : tail t) : coord t ∈ Icc (-1:ℝ) 1 := by
  rw [coord]
  constructor <;> linarith only [ht.1,ht.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem tiny (ht : tail t) : Real.exp (-t) ≤ 1/2^128 := by
  have hp : (2:ℝ)^128 ≤ Real.exp 128 := by
    rw [show (128:ℝ)=(128:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 128
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (hp.trans (Real.exp_le_exp.mpr ht.1))

theorem phase_mem (ht : tail t) : angle t ∈ Ioc 0 Real.pi := by
  rw [angle]
  exact ⟨by positivity,mul_le_of_le_one_right Real.pi_pos.le
    ((tiny ht).trans (by norm_num))⟩

theorem valid_log (ht : tail t) : 0 < 1-Real.exp (-t)/2 := by linarith only [tiny ht]

theorem rem_bounds (ht : tail t) : remainder t ∈ Icc (0:ℝ) (1/2^128) := by
  have hp := valid_log ht
  have he := Real.exp_pos (-t)
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith only [he])),?_⟩
  rw [remainder,← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  linarith only [tiny ht]

theorem realZ (ht : tail t) :
    centerZ (angle t) = 1/(den (coord t)+remainder t) := by
  have hp := (phase_mem ht).1
  have hh : centerArg (angle t) = 2*Real.exp (-t)*(1-Real.exp (-t)/2) := by
    rw [centerArg,centerA,angle]
    field_simp [Real.pi_ne_zero]
    ring
  rw [centerZ,if_neg hp.ne',hh,Real.log_mul (by positivity) (valid_log ht).ne',
    Real.log_mul two_pos.ne' (Real.exp_pos _).ne',Real.log_exp,den,coord,remainder,one_div]
  congr 1
  ring

theorem z_error (ht : tail t) :
    |1/den (coord t)-centerZ (angle t)| ≤ 1/2^128 := by
  have hd := lower (coord_mem ht)
  have hp := (positive (coord_mem ht))
  have hr := rem_bounds ht
  have hh := add_pos_of_pos_of_nonneg hp hr.1
  rw [realZ ht,div_sub_div _ _ hp.ne' hh.ne',one_mul,mul_one,add_sub_cancel_left,
    abs_div,abs_of_nonneg hr.1,abs_of_pos (mul_pos hp hh)]
  exact (div_le_self hr.1 (one_le_mul_of_one_le_of_one_le
    (by linarith only [hd]) (by linarith only [hd,hr.1]))).trans hr.2

end
end VortexM2.Aspen
