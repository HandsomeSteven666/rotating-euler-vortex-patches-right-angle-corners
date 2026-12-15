import VortexM2.DozenDensity

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def step (d : ℝ) (i : ℕ) := min 1 (max 0 (12 * coord d - (i:ℝ)))
def hat (i : Id) (d : ℝ) := step d i - step d (i.val+1)

theorem step_cont (i : ℕ) : Continuous (fun d : PhaseInterval => step d i) :=
  continuous_const.min (continuous_const.max
    ((continuous_const.mul coord_cont.restrict).sub continuous_const))

def basis (i : Id) : WeightedBanach :=
  ⟨⟨fun d => hat i d, (step_cont i).sub (step_cont (i.val+1))⟩,by
    change step 0 i - step 0 (i.val+1) = 0
    have he (j : ℕ) : step 0 j = 0 := by
      simp [step,coord]
    rw [he,he,sub_self]⟩

def correction : Factors 12 := ⟨basis,v,v_int⟩

theorem hat_pos (i : Id) (d : ℝ) : 0 ≤ hat i d := by
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ i.val)) _))

theorem hat_sum (d : ℝ) : (∑ i : Id, hat i d) ≤ 1 := by
  have he : (∑ i : Id, hat i d) = step d 0 - step d 12 :=
    (Fin.sum_univ_eq_sum_range (fun i => step d i - step d (i+1)) 12).trans
      (Finset.sum_range_sub' (step d) 12)
  rw [he]
  have hn : 0 ≤ step d 12 := le_min zero_le_one (le_max_left _ _)
  exact (sub_le_self _ hn).trans (min_le_left _ _)

theorem hat_zero (i : Id) : hat i 0 = 0 := (basis i).2

end
end VortexM2.Dozen
