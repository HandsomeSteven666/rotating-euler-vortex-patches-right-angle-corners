import VortexM2.WindowLocal

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem integrable (hg : Frame P G Y) (hz : z ∈ Flat.chart) :
    IntervalIntegrable (sectionAt P z) volume 0 R := by
  have hm : Measurable (sectionAt P z) := by
    have hP := hg.cont.measurable
    have ht := Real.continuous_arctan.measurable
    unfold sectionAt Primitive.plane moved logAnti Flat.profile mellinQ shift
    fun_prop
  apply (Flat.hull_price.1.const_mul (10:ℝ)).mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le rp.le]
  have hh : ∀ᵐ u ∂volume.restrict (Ioc 0 R), u ≠ 1 :=
    ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hh,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with u hn hu
  obtain ⟨hp,hq⟩ := qs hg hz hu
  have hd : Tiny (Limit.angle 128) := ⟨Limit.angle_phase (by norm_num),by rw [Limit.weight_angle]⟩
  have he := Flat.height_le hd hu hn hp
    (show Flat.profile P z u ∈ Icc 0 5 from ⟨hq.1,hq.2.trans (by norm_num)⟩)
    (show (0:ℝ) ∈ Icc 0 5 by constructor <;> norm_num)
  have hc : M2Tail.column (mellinQ P z) u 0 = 0 := by simp [M2Tail.column]
  rw [hc,sub_zero,sub_zero,abs_of_nonneg hq.1] at he
  rw [Real.norm_eq_abs,sectionAt,← plane_eq hu.1 hn]
  exact he.trans ((mul_le_mul_of_nonneg_left hq.2
    (by linarith only [Flat.hull_lo u] : 0 ≤ 5*Flat.hull u)).trans_eq (by ring))

theorem fragment (hg : Frame P G Y) (hz : z ∈ Flat.chart)
    (ha : 0 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) :
    |∫ u in a..b, sectionAt P z u| ≤ 256*(b-a) := by
  rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [uIoc_of_le hab] at hu
  have hx : u ∈ Ioc 0 R := ⟨ha.trans_lt hu.1,hu.2.trans (hb.trans (by linarith only [big]))⟩
  obtain ⟨hp,hq⟩ := qs hg hz hx
  rw [Real.norm_eq_abs]
  exact plane_le hp ⟨hx.1.le,hu.2.trans hb⟩ hq

end
end VortexM2.Window
