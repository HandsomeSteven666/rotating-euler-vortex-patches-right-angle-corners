import VortexM2.ParabolicWalls
import VortexM2.EndpointBounds

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

/- Pointwise bounds for the two wedge comparisons. The two elementary
hyperbolic lower estimates below also occur privately in PeriodicLogDecomp. -/
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => hd t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono left_mem_Ici hx hx)

private theorem sinh_ge_self_of_nonneg {v : ℝ} (hv : 0 ≤ v) : v ≤ Real.sinh v := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.sinh t - t)
    (f' := fun t => Real.cosh t - 1)
    (fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    (by simp) (fun t _ => by dsimp only; linarith [Real.one_le_cosh t]) hv
  dsimp only at h
  linarith

theorem cosh_low (v : ℝ) : v ^ 2 / 2 ≤ Real.cosh v - 1 := by
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cosh t - 1 - t ^ 2 / 2)
      (f' := fun t => Real.sinh t - t)
      (fun t => by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
        exact ((Real.hasDerivAt_cosh t).sub_const 1).sub h1)
      (by norm_num) (fun t ht => by dsimp only; linarith [sinh_ge_self_of_nonneg ht]) hx
    dsimp only at h
    linarith
  rcases le_total 0 v with hv | hv
  · exact hnonneg v hv
  · simpa [Real.cosh_neg] using hnonneg (-v) (by linarith)


theorem pi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]

theorem sin_low (hx : x ∈ Icc 0 (Real.pi/2)) : x/2 ≤ Real.sin x := by
  have hh : 1/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [pi4])
  linarith only [Real.mul_le_sin hx.1 hx.2,mul_le_mul_of_nonneg_right hh hx.1]

theorem sin_up (hx : 0 ≤ x) : Real.sin x ≤ x :=
  (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hx))

theorem angular {x : ℝ} (hx : |x| ≤ Real.pi) (y : ℝ) : x^2 ≤ 8*kernelN x y := by
  have h : 1/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi4,Real.pi_pos]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),kernelN_angular_minorant (y := y) hx]

theorem radial (x y : ℝ) : y^2 ≤ 2*kernelN x y := by
  unfold kernelN
  linarith [cosh_low (v := y),Real.cos_le_one x]

theorem upper (x : ℝ) (hy : y ∈ Icc 0 12) : kernelN x y ≤ 1000000*y^2 + x^2/2 := by
  have he : Real.exp 12 ≤ 1000000 := by
    rw [show (12:ℝ) = (12:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _).trans (by norm_num)
  have hc : Real.cosh 12 ≤ 1000000 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_one_iff.mpr (by norm_num : -(12:ℝ) ≤ 0)]
  unfold kernelN
  linarith only [cosh_sub_one_quad hy.1 hy.2,one_sub_cos_le_quad x,
    mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

theorem near_upper (x : ℝ) (hy : y ∈ Icc 0 1) : kernelN x y ≤ 3*y^2 + x^2/2 := by
  have hc : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    linarith [Wall.exp_one,Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ) ≤ 0)]
  unfold kernelN
  linarith only [cosh_sub_one_quad hy.1 hy.2,one_sub_cos_le_quad x,
    mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

theorem far_den (hr : r ∈ Icc 0 Real.pi) (hx : x ∈ Icc 0 Real.pi)
    (hxv : x ≤ v) (hvy : y ≤ 2*v) (hy : y ∈ Icc 0 12) :
    kernelN r y ≤ 9000000*kernelN (r-x) v := by
  have hp : |r-x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2,hr.1],by linarith [hx.1,hr.2]⟩
  have h1 := angular hp v
  have h2 := radial (r-x) v
  have h3 : y^2 ≤ 4*v^2 := by nlinarith [pow_le_pow_left₀ hy.1 hvy 2]
  have h4 : x^2 ≤ v^2 := by nlinarith [hx.1]
  linarith only [upper r hy,h1,h2,h3,h4,sq_nonneg (r-2*x),sq_nonneg v]
#print axioms far_den

end
end VortexM2.Wedge
