import VortexM2.ShelfColumn
import VortexM2.ShelfWeight

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis

theorem active (hd : d ∈ Region 2) : Dozen.blend d = fun s => Dozen.hat 0 d * Dozen.q 0 s := by
  have hp := hd.1
  have hh : 12 * Dozen.coord d ≤ 1 := by
    rw [Dozen.coord,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(tiny hd).2]
  have he (j : ℕ) (hj : 1 ≤ j) : Dozen.step d j = 0 := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Dozen.step,max_eq_left (sub_nonpos.mpr (hh.trans hj')),min_eq_right zero_le_one]
  funext s
  unfold Dozen.blend
  refine Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) ?_
  intro i _ hi
  have h : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun hc => hi (Fin.ext hc))
  rw [Dozen.hat,he _ h,he _ (by omega),sub_self,zero_mul]

theorem blend (hd : d ∈ Region 2) :
    Integrable (Dozen.blend d) phaseMeasure ∧ (∫ s, |Dozen.blend d s| ∂phaseMeasure) ≤ 1/10 := by
  have hu : Dozen.hat 0 d ≤ 48*d :=
    (Finset.single_le_sum (f:=fun i => Dozen.hat i d)
      (fun i _ => Dozen.hat_pos i d) (Finset.mem_univ 0)).trans (hats hd.1)
  rw [active hd]
  refine ⟨first_int.1.const_mul (Dozen.hat 0 d),?_⟩
  simp_rw [abs_mul,abs_of_nonneg (Dozen.hat_pos 0 d),integral_const_mul]
  exact (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num))) first_int.2
    (integral_nonneg fun _ => abs_nonneg _) (by norm_num [cutoff])).trans (by norm_num [cutoff])

theorem single (hd : d ∈ Region 3) :
    Integrable (Clip.single d) phaseMeasure ∧ (∫ s, |Clip.single d s| ∂phaseMeasure) ≤ 1/100 := by
  have hp := hd.1
  have hu : |Solo.u d| ≤ 8*d := by
    rw [Solo.u,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg d]
  refine ⟨solo_int.1.const_mul (Solo.u d),?_⟩
  simp_rw [Clip.single,abs_mul,integral_const_mul]
  exact (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num))) solo_int.2
    (integral_nonneg fun _ => abs_nonneg _) (by norm_num [cutoff])).trans (by norm_num [cutoff])

end
end VortexM2.Shelf
