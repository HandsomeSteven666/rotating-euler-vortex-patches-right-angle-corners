import VortexM2.PlaneFitSum

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}
variable {H : Wall.Poly}
open Fine (scale scale_pos)

theorem short_le (hh : Hol.short H) (hx : x ∈ Icc (0:ℝ) (1/44)) :
    |Density.short H x| ≤ 2 := by
  have he : ‖(Density.coord x:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Density.coords hx).trans (by norm_num)
  have hu : (0:ℝ) < Density.unit := by norm_num [Density.unit]
  have hw : (Disk.weight H:ℝ) ≤ 2*(Density.unit:ℝ) := by
    unfold Hol.short at hh
    exact_mod_cast hh
  have ht := Disk.value_le H he
  rw [Disk.value_real,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [Density.short,abs_div,abs_of_pos hu,div_le_iff₀ hu]
  exact ht.trans hw

theorem endpoint_diff (hh : Hol.short H) (hx : x ∈ Icc (0:ℝ) (1/44))
    (hy : y ∈ Icc (0:ℝ) (1/44)) :
    |Density.endpoint H x - Density.endpoint H y| ≤ 2 * |x-y| := by
  rw [← Density.integrated, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact short_le hh (uIcc_subset_Icc hy hx (uIoc_subset_uIcc ht))

theorem endpoint_abs (hh : Hol.short H) (hx : x ∈ Icc (0:ℝ) (1/44)) :
    |Density.endpoint H x| ≤ 1 := by
  have he : ‖88*(x:ℂ)-1‖ ≤ 2 := by
    rw [show 88*(x:ℂ)-1 = (Density.coord x:ℂ) by simp [Density.coord],
      Complex.norm_real,Real.norm_eq_abs]
    exact (Density.coords hx).trans (by norm_num)
  have ht := Hol.endpoint_le hh he
  rwa [Hol.endpoint_real,Complex.norm_real,Real.norm_eq_abs] at ht

end
end VortexM2.PlaneFit
