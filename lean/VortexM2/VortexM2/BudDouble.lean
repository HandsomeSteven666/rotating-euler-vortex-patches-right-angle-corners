import VortexM2.BudCodes

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def delta (i j : ℕ) :=
  let u := arg i j
  Block.plus width (Block.plus width ((arg i (j+1)).scale base) (scalar (base^2)))
    ((u.times u).scale (-2))

def check (i j : ℕ) := Block.test width 337 (2^124) (delta i j)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem v0 : (List.range 6).all (check 0) = true := by decide +kernel
theorem v1 : (List.range 6).all (check 1) = true := by decide +kernel
theorem v2 : (List.range 6).all (check 2) = true := by decide +kernel
theorem v3 : (List.range 6).all (check 3) = true := by decide +kernel
theorem v4 : (List.range 6).all (check 4) = true := by decide +kernel
theorem v5 : (List.range 6).all (check 5) = true := by decide +kernel
theorem v6 : (List.range 6).all (check 6) = true := by decide +kernel
theorem v7 : (List.range 6).all (check 7) = true := by decide +kernel
theorem v8 : (List.range 6).all (check 8) = true := by decide +kernel
theorem v9 : (List.range 6).all (check 9) = true := by decide +kernel

theorem validated (hi : i < 10) : (List.range 6).all (check i) = true := by
  interval_cases i
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9

theorem doubling (hi : i < 10) (hj : j < 6) (hx : x ∈ Icc (-1:ℝ) 1) :
    |rotate i (j+1) x-(2*rotate i j x^2-1)| ≤ 1/2^109 := by
  have ht := List.all_eq_true.mp (validated hi)
    j (List.mem_range.mpr hj)
  have hs := ((((arg_ok i (j+1)).scale base).plus (scalar_ok width (base^2))).plus
    (((arg_ok i j).times (arg_ok i j)).scale (-2))).bound ht hx
  rw [abs_le,base] at hs
  push_cast at hs
  rw [abs_le]
  constructor <;> linarith only [hs.1,hs.2]

theorem growth (hj : j < 7) : (5:ℝ)^j/2^108 ≤ 1/2^94 := by
  have hh : (5:ℝ)^j ≤ 5^6 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hh]

theorem close (hi : i < 10) (hx : x ∈ Icc (-1:ℝ) 1) (hz : 2*zCoord i x-1 ∈ Icc (-1:ℝ) 1)
    (hj : j < 7) : |rotate i j x-basis j (2*zCoord i x-1)| ≤ 5^j/2^108 := by
  induction j with
  | zero => norm_num [rotate,basis,chebEval]
  | succ j ih =>
    have hv := ih (by omega)
    have hw := basis_bound j hz
    have hp := abs_le.mp (hv.trans (growth (by omega)))
    have hq := abs_le.mp hw
    have hh : |rotate i j x + basis j (2*zCoord i x-1)| ≤ 9/4 := by
      rw [abs_le]
      constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2]
    have hd := mul_le_mul hv hh (abs_nonneg _) (by positivity)
    have he := doubling hi (by omega : j < 6) hx
    rw [step _ hz]
    refine (abs_sub_le _ (2*rotate i j x^2-1) _).trans ((add_le_add_right he _).trans ?_)
    rw [sub_sub_sub_cancel_right,← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_pos (by norm_num :
      (0:ℝ) < 2),pow_succ (5:ℝ)]
    rw [mul_comm] at hd
    have hn : (1:ℝ) ≤ 5^j := one_le_pow₀ (by norm_num)
    linarith only [hn,hd]

end
end VortexM2.Bud
