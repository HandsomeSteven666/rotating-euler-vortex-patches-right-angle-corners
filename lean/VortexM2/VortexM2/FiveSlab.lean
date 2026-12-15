import VortexM2.FiveRotate

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def liftCost (y : ℝ) := roof-level + |level-y| - |roof-y|

def slabCost (x z y : ℝ) := z*liftCost y -
  delta * (z*kernelU Real.pi y + (z-Real.sin z)*tilt y) +
  corr 0 z (roof-y) - corr x z (level-y)

theorem slab_int (x z : ℝ) (hl : level ≠ y) (hr : roof ≠ y) :
    IntervalIntegrable (slab x y) volume 0 z ∧
    (∫ s in (0:ℝ)..z, slab x y s) = slabCost x z y := by
  have i := (logs_cont x (sub_ne_zero.mpr hl)).intervalIntegrable (μ := volume) 0 z
  have j := (logs_cont 0 (sub_ne_zero.mpr hr)).intervalIntegrable (μ := volume) 0 z
  have k := Real.continuous_cos.intervalIntegrable (μ := volume) 0 z
  have p := (continuous_const (y := roof-level)).intervalIntegrable (μ := volume) 0 z
  have q := (continuous_const (y := kernelU Real.pi y + tilt y)).intervalIntegrable (μ := volume) 0 z
  have f := ((p.add i).sub j)
  have g := (q.sub (k.mul_const (tilt y))).const_mul delta
  refine ⟨f.sub g,?_⟩
  unfold slab
  rw [intervalIntegral.integral_sub f g,intervalIntegral.integral_sub (p.add i) j,
    intervalIntegral.integral_add p i,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub q (k.mul_const (tilt y)),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    log_integral _ _ (sub_ne_zero.mpr hl),log_integral _ _ (sub_ne_zero.mpr hr)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_sin u) k,
    Real.sin_zero,smul_eq_mul,smul_eq_mul,slabCost,liftCost]
  ring

theorem diff_cont (d : ℝ) (hy : 0 < y) (hl : level ≠ y) (hr : roof ≠ y) :
    Continuous (fun s => diff d s y) := by
  have h (a t : ℝ) (ht : t ≠ y) : Continuous (fun s => source a t (s,y)) :=
    ((continuous_const (y := weight 5 y)).mul (kernelW_angle_continuous a t y hy ht)).sub
      ((continuous_const (y := 2*height 5 t)).mul ((continuous_const (y := weight 5 y)).mul (kernelU_angle_continuous hy)))
  exact (h _ _ hr).sub (h _ _ hl)

theorem row_le (d : ℝ) (ha : a ≤ Real.pi) (hy : 0 < y) (hl : level ≠ y) (hr : roof ≠ y) :
    row d a y ≤ 2*(weight 5 y * slabCost (Real.pi-d) (Real.pi-a) y) := by
  let f := fun s => diff d s y
  have hi : Continuous (fun s => f (Real.pi-s)) :=
    (diff_cont d hy hl hr).comp (continuous_const.sub continuous_id')
  obtain ⟨i,h⟩ := slab_int (Real.pi-d) (Real.pi-a) hl hr
  have he := intervalIntegral.integral_mono_on (sub_nonneg.mpr ha)
    (hi.intervalIntegrable _ _) (i.const_mul (2*weight 5 y))
    (fun s _ => (raw_eq d (Real.pi-s) y).trans_le
      (mul_le_mul_of_nonneg_left (slab_le hy _ _) (by unfold weight; positivity)))
  rw [intervalIntegral.integral_comp_sub_left,sub_sub_cancel,sub_zero,
    intervalIntegral.integral_const_mul,h,mul_assoc] at he
  exact he

end
end VortexM2.Five
