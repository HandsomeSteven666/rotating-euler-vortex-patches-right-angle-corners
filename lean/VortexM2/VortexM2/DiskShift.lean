import VortexM2.DiskChange

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

theorem prod_le (hz : parameter Z) (hv : ‖V‖ ≤ 48) : ‖Z*V‖ ≤ 3/7 := by
  rw [norm_mul]
  exact (mul_le_mul (small hz) hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem lower (hz : parameter Z) (hv : ‖V‖ ≤ 48) : 4/7 ≤ ‖1-Z*V‖ := by
  have he := norm_add_le (1-Z*V) (Z*V)
  rw [sub_add_cancel,norm_one] at he
  linarith only [he,prod_le hz hv]

theorem dne (hz : parameter Z) (hv : ‖V‖ ≤ 48) : 1-Z*V ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 4/7).trans_le (lower hz hv))

theorem shift_eq (hz : parameter Z) (hv : ‖V‖ ≤ 48) :
    shift Z V-Z = shift Z V*(Z*V) := by
  have hh := dne hz hv
  unfold shift
  field_simp
  ring

theorem shifted (hz : parameter Z) (hv : ‖V‖ ≤ 48) : region (shift Z V) := by
  have hp : ‖shift Z V‖ ≤ 1/64 := by
    rw [shift,norm_div,div_le_iff₀ (norm_pos_iff.mpr (dne hz hv))]
    linarith only [small hz,lower hz hv]
  refine ⟨hp,?_⟩
  have hd := mul_le_mul hp (prod_le hz hv) (norm_nonneg _) (by norm_num)
  rw [← norm_mul,← shift_eq hz hv] at hd
  rw [show 88*shift Z V-1 = 88*Z-1+88*(shift Z V-Z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [near hz,hd]

theorem shift_diff (hz : parameter Z) (hv : ‖V‖ ≤ 48) :
    ‖shift Z V - Z‖ ≤ 1/7168*‖V‖ := by
  rw [shift_eq hz hv,← mul_assoc,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (shifted hz hv).1 (small hz) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)) (norm_nonneg _)

theorem shift_holo (hz : parameter Z) (hv : ‖V‖ ≤ 48) :
    AnalyticAt ℂ (fun X => shift X V) Z :=
  analyticAt_id.div (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) (dne hz hv)

end
end VortexM2.Disk
