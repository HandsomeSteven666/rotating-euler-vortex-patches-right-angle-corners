import VortexM2.AxisCoarsePoint
import VortexM2.FoldSizes

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem cheb (hz : |z| ≤ 2) (n : ℕ) : |chebEval n z| ≤ 5^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebEval]
  | one => rw [chebEval,pow_one];linarith only [hz]
  | more n ih ih' =>
    rw [chebEval]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos two_pos]
    have hc := mul_le_mul (mul_le_mul_of_nonneg_left hz two_pos.le) ih'
      (abs_nonneg _) (by norm_num)
    rw [pow_succ] at hc
    rw [pow_succ,pow_succ]
    linarith only [hc,ih,pow_pos (show (0:ℝ)<5 by norm_num) n]

theorem data : ∀ (i : Dozen.Id) (j : Fin 8), |(Dozen.data.getD i []).getD j 0| ≤ (300000:ℤ) :=
  by decide +kernel

theorem polynomial (i : Dozen.Id) (hz : |z| ≤ 2) :
    |Dozen.poly i z| ≤ 8*(300000*5^7) := by
  unfold Dozen.poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _j ∈ Finset.range 8, (300000:ℝ)*5^7) (Finset.sum_le_sum ?_) (by norm_num)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [abs_mul]
  have hi : |((Dozen.data.getD i []).getD j 0:ℝ)| ≤ (300000:ℝ) := by
    exact_mod_cast data i ⟨j,hj'⟩
  exact mul_le_mul hi ((cheb hz j).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (by omega))) (abs_nonneg _) (by norm_num)

theorem ratio2 (i : Dozen.Id) : SmallRatio (Dozen.ratio i) := by
  refine ⟨(Fold.size2 i).meas,?_⟩
  intro s hs
  have hp := hs.1
  have hc : 0 ≤ Dozen.coord s := div_nonneg hp.le (by positivity)
  have hh : Dozen.coord s ≤ 1 := (div_le_one (by positivity : 0 < s+1/4)).mpr (by linarith)
  have he : |Dozen.arg s| ≤ 2 := by unfold Dozen.arg;rw [abs_le];constructor <;> linarith only [hc,hh]
  rw [Dozen.ratio,abs_div,abs_of_pos (by positivity : 0 < 1024*(s+1/4)^2),
    div_le_iff₀ (by positivity)]
  linarith only [polynomial i he,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4)
    (le_add_of_nonneg_left hp.le) 2]

theorem ratio3 : SmallRatio Solo.ratio := by
  refine ⟨Fold.size3.meas,?_⟩
  intro s hs
  have hp := hs.1
  have ht : s ≤ 4 := hs.2.trans Real.pi_lt_four.le
  rw [Solo.ratio,abs_div,abs_of_pos (by positivity : 0 < 11*(s+1/4)^2),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [sq_nonneg s,hp,ht]

end
end VortexM2.Axis
