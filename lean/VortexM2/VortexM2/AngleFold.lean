import VortexM2.AnglePrimitive

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def integ (y x : ℝ) := ∫ s in (0:ℝ)..x, Real.log (kernelN s y)
def mean (y : ℝ) := Real.pi * (|y| - Real.log 2)
def base (n : ℕ) (y x : ℝ) := prim n x y - prim n 0 y
def fold (n : ℕ) (y x : ℝ) :=
  if x ≤ Real.pi then base n y x else 2*mean y - base n y (2*Real.pi-x)
def fee (n : ℕ) : ℝ := 2*(1/3:ℝ)^n * Real.pi

theorem difference (hy : y ≠ 0) (a b : ℝ) :
    (∫ s in a..b, Real.log (kernelN s y)) = integ y b - integ y a := by
  have h := log_kernelN_continuous hy
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 a) (h.intervalIntegrable a b))

theorem half (hy : y ≠ 0) : integ y Real.pi = mean y := by
  have h := kernelN_log_half_mean (abs_pos.mpr hy)
  simpa only [integ,mean,kernelN,Real.cosh_abs] using h

theorem flip (hy : y ≠ 0) (x : ℝ) : integ y x + integ y (2*Real.pi-x) = 2*mean y := by
  let f := fun s => Real.log (kernelN s y)
  have h := intervalIntegral.integral_comp_sub_left (a := x) (b := Real.pi) f (2*Real.pi)
  have e : (fun s => f (2*Real.pi-s)) = f := by
    funext s
    simp [f,kernelN,Real.cos_two_pi_sub]
  rw [e,show 2*Real.pi-Real.pi=Real.pi by ring] at h
  unfold f at h
  rw [difference hy,difference hy,half hy] at h
  linarith

theorem error_base (n : ℕ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ 9/5) (h0 : y ≠ 0) :
    |integ y x - base n y x| ≤ fee n := by
  have ha := approx_cont n h0
  rw [integ,base,← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => prim_deriv n s h0) (ha.intervalIntegrable 0 x),
    ← intervalIntegral.integral_sub ((log_kernelN_continuous h0).intervalIntegrable 0 x)
      (ha.intervalIntegrable 0 x),← Real.norm_eq_abs]
  unfold fee
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(1/3:ℝ)^n))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := x)
    (f := fun s => Real.log (kernelN s y) - approx n s y) (C := 2*(1/3:ℝ)^n) (by
      intro s hs
      rw [Real.norm_eq_abs]
      apply pointwise _ _ hy h0
      rw [mem_uIoc] at hs
      rcases abs_le.mp hx with ⟨ha',hb'⟩
      apply abs_le.mpr
      rcases hs with hs|hs <;> constructor <;> linarith [Real.pi_pos,hs.1,hs.2])
  simpa only [sub_zero] using h

theorem error_fold (n : ℕ) (hx : x ∈ Icc (-Real.pi) (2*Real.pi))
    (hy : |y| ≤ 9/5) (h0 : y ≠ 0) : |integ y x - fold n y x| ≤ fee n := by
  unfold fold
  split
  · exact error_base n (abs_le.mpr ⟨hx.1,by assumption⟩) hy h0
  have he : |2*Real.pi-x| ≤ Real.pi := abs_le.mpr
    ⟨by linarith [hx.2,Real.pi_pos],by linarith⟩
  rw [show integ y x - (2*mean y - base n y (2*Real.pi-x)) =
    -(integ y (2*Real.pi-x) - base n y (2*Real.pi-x)) by linarith only [flip h0 x],abs_neg]
  exact error_base n he hy h0

end
end VortexM2.Angle
