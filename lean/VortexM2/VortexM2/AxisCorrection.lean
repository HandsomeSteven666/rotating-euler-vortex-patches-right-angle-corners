import VortexM2.AxisRatios
import VortexM2.AxisCoarseTotal
import VortexM2.ClipApply

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem hats (hd : 0 < d) : (∑ i : Dozen.Id, Dozen.hat i d) ≤ 48*d := by
  have he : (∑ i : Dozen.Id, Dozen.hat i d) = Dozen.step d 0 - Dozen.step d 12 :=
    (Fin.sum_univ_eq_sum_range (fun i => Dozen.step d i - Dozen.step d (i+1)) 12).trans
      (Finset.sum_range_sub' (Dozen.step d) 12)
  have hn : 0 ≤ Dozen.step d 12 := le_min zero_le_one (le_max_left _ _)
  have ha : Dozen.coord d ≤ 4*d := by
    rw [Dozen.coord,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg d]
  rw [he]
  apply (sub_le_self _ hn).trans
  rw [Dozen.step,Nat.cast_zero,sub_zero]
  exact (min_le_right _ _).trans (max_le (by positivity) (by linarith only [ha]))

def negligible (C : ℝ → ℝ) := Integrable C phaseMeasure ∧ (∫ s, |C s| ∂phaseMeasure) ≤ 1/1000

theorem tiny (hd : d ∈ Zone) : 48*d*(24*10^13) ≤ 1/1000 := by
  have he : 48*(Corner.stop/2)*(24*10^13) ≤ 1/1000 := by norm_num [Corner.stop]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.2 (by norm_num)) (by norm_num)).trans he

theorem blend (hf : Ridge.Data Scalar.old) (hd : d ∈ Zone) : negligible (Dozen.blend d) := by
  have hh (i : Dozen.Id) : Integrable (Dozen.q i) phaseMeasure ∧
      (∫ s, |Dozen.q i s| ∂phaseMeasure) ≤ 24*10^13 := mixed_bound (by decide) hf (ratio2 i)
  have ha (i : Dozen.Id) := (hh i).1.const_mul (Dozen.hat i d)
  have hb (i : Dozen.Id) := (hh i).1.abs.const_mul (Dozen.hat i d)
  have hi : Integrable (Dozen.blend d) phaseMeasure := integrable_finset_sum _ fun i _ => ha i
  refine ⟨hi,(integral_mono hi.abs (integrable_finset_sum Finset.univ fun i _ => hb i) ?_).trans ?_⟩
  · intro s
    refine (Finset.abs_sum_le_sum_abs (fun i => Dozen.hat i d * Dozen.q i s) _).trans_eq
      (Finset.sum_congr rfl ?_)
    intro i _
    rw [abs_mul,abs_of_nonneg (Dozen.hat_pos i d)]
  rw [integral_finset_sum _ (fun i _ => hb i)]
  refine le_trans (b:=∑ i : Dozen.Id, Dozen.hat i d * (24*10^13)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hh i).2 (Dozen.hat_pos i d)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hats hd.1) (by norm_num)).trans (tiny hd)

theorem single (hf : Ridge.Data Solo.F) (hd : d ∈ Zone) : negligible (Clip.single d) := by
  have hh : Integrable Solo.q phaseMeasure ∧ (∫ s, |Solo.q s| ∂phaseMeasure) ≤ 24*10^13 :=
    mixed_bound (by decide) hf ratio3
  have hp := hd.1
  have hu : |Solo.u d| ≤ 48*d := by
    rw [Solo.u,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hp,sq_nonneg d]
  refine ⟨hh.1.const_mul _,?_⟩
  simp_rw [Clip.single,abs_mul,integral_const_mul]
  exact (mul_le_mul hu hh.2 (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans (tiny hd)

end
end VortexM2.Axis
