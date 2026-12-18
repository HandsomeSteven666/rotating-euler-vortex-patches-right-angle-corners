import VortexM2.BoughReal
import VortexM2.ReachBudget

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (exp)
open BoundaryLog Bridge
open Canopy (axis Site)

theorem points (hx : Site x) (hl : 20 ≤ L) : x*Limit.angle L ∈ Ioc 0 Real.pi := by
  have hd := Limit.angle_phase (show 1 ≤ L by linarith only [hl])
  have hh := Reach.after_eleven (by linarith only [hl] : 11 ≤ L)
  exact ⟨mul_pos hx.range.1 hd.1, (mul_le_mul hx.range.2 hh hd.1.le
    (by norm_num)).trans (by linarith only [Real.pi_gt_three])⟩

theorem leaf_real (ht : audit A = true) (hg : Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hx : Site x) (hl : 20 ≤ L) (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97)
    (he : Primitive.center m k (p*Limit.angle L) (F (Limit.angle L)) =
      u*polarUnit (Orbit.angle m k (x*Limit.angle L))) :
    leaf A m k x p L =
      piece u (polarUnit (Orbit.angle m k (x*Limit.angle L)))
        (Primitive.rad m (F (x*Limit.angle L))) / ((Limit.angle L/m:ℝ):ℂ) := by
  have hz : 14 ≤ (L:ℂ).re := by rw [Complex.ofReal_re];linarith only [hl]
  have hd := Limit.angle_phase (show 1 ≤ L by linarith only [hl])
  have hu := tiny hm hz
  rw [scale_real] at hu
  have hv := lift_real hg zero_lt_one (show 1*Limit.angle L ∈ Ioc 0 Real.pi by
    rw [one_mul];exact hd)
  rw [one_mul] at hv
  have hp : 0 < m := lt_of_lt_of_le (by decide) hm.1
  rw [leaf,scale_real]
  refine chunk_real (div_pos hd.1 (by positivity)) hu (side_apart ht hx hz ha hb)
    (base_apart ht hx hz) ?_ ?_ ?_
  · rw [lift_real hg hx.range.1 (points hx hl)]
    have hh := scaled_ray hd.1 m 0 (F (x*Limit.angle L))
    simp only [axis,Complex.ofReal_zero,zero_mul,zero_sub] at hh
    rw [hh,Tangent.vertical]
  · rw [hv,scaled_ray hd.1,ray_eq,he]
  · have hh := scaled_ray hd.1 m x 0
    rw [zero_div,Complex.ofReal_zero,sub_zero] at hh
    rw [hh,ray_eq,Orbit.center_eq]

theorem total_real (ht : audit A = true) (hg : Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hx : Site x) (hl : 20 ≤ L) :
    (total A m x L).re = Limit.angle L * shortDensity m F (Limit.angle L) (x*Limit.angle L) := by
  have hp : |x-1| ≤ |x+1| := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one),abs_le]
    constructor <;> linarith only [hx.range.1]
  have hu : |x+1| ≤ 97 := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one)]
    linarith only [hx.range.2]
  have hd := (Limit.angle_phase (show 1 ≤ L by linarith only [hl])).1
  have hn : 0 < m := lt_of_lt_of_le (by decide) hm.1
  rw [total,Complex.re_sum,shortDensity,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := leaf_real (k:=k) (u:=mfoldPolarPoint m (Limit.angle L) (F (Limit.angle L)))
    ht hg hm hx hl hp hu (by rw [add_mul,one_mul,shifted])
  have h2 := leaf_real (k:=k) (u:=conj (mfoldPolarPoint m (Limit.angle L) (F (Limit.angle L))))
    ht hg hm hx hl le_rfl (hp.trans hu) (by rw [sub_mul,one_mul,reversed])
  rw [h1,h2,← add_div,Complex.div_ofReal_re,nearPair]
  field_simp
  ring

end
end VortexM2.Bough
