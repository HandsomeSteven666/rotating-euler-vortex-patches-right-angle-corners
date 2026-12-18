import VortexM2.BoughGap
import VortexM2.TangentFirst

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (exp log)
open Canopy (axis axis_size)
open BoundaryLog (pad)

/-- Keep the curvature term in the exponential. The scale U never vanishes,
including on the complex continuation of the parameter interval. -/
def Tiny (U : ℂ) := U ≠ 0 ∧ ‖U‖ ≤ 1/100000
def chord (U X Y : ℂ) := (exp (U*X)-exp (U*Y))/U

theorem shrink (hu : Tiny U) (hx : ‖X‖ ≤ 128) : ‖U*X‖ ≤ 1/200 := by
  rw [norm_mul]
  exact (mul_le_mul hu.2 hx (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem exp_near (hu : Tiny U) (hx : ‖X‖ ≤ 128) : ‖exp (U*X)-1‖ ≤ 1/100 :=
  (Tangent.one_term (shrink hu hx) (by norm_num)).trans (by norm_num)

theorem exp_le (hu : Tiny U) (hx : ‖X‖ ≤ 128) : ‖exp (U*X)‖ ≤ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub (exp (U*X)) 1 0
  rw [sub_zero,sub_zero,norm_one] at h
  linarith only [h,exp_near hu hx]

theorem exp_diff (hu : Tiny U) (hx : ‖X‖ ≤ 128) (hy : ‖Y‖ ≤ 128) :
    ‖exp (U*X)-exp (U*Y)‖ ≤ 512*‖U‖ := by
  have h (V : ℂ) (hv : ‖V‖ ≤ 128) : ‖exp (U*V)-1‖ ≤ 256*‖U‖ := by
    have ht := Tangent.one_term (le_refl ‖U*V‖) ((shrink hu hv).trans (by norm_num))
    rw [norm_mul] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hv (norm_nonneg U)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    ((add_le_add (h X hx) ((norm_sub_rev _ _).le.trans (h Y hy))).trans_eq (by ring))

theorem chord_close (hu : Tiny U) (hx : ‖X‖ ≤ 128) (hy : ‖Y‖ ≤ 128) :
    ‖chord U X Y-(X-Y)‖ ≤ ‖X-Y‖/100 := by
  let D := Metric.closedBall (0:ℂ) (1/200)
  have hd (z : ℂ) (_ : z ∈ D) :
      HasDerivWithinAt (fun z => exp z-z) (exp z-1) D z :=
    ((Complex.hasDerivAt_exp z).sub (hasDerivAt_id' z)).hasDerivWithinAt
  have hb (z : ℂ) (hz : z ∈ D) : ‖exp z-1‖ ≤ 1/100 := by
    have he : ‖z‖ ≤ 1/200 := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
    exact (Tangent.one_term he (by norm_num)).trans (by norm_num)
  have hh := (convex_closedBall (0:ℂ) (1/200)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (show U*Y ∈ D by simpa only [D,Metric.mem_closedBall,dist_zero_right] using shrink hu hy)
    (show U*X ∈ D by simpa only [D,Metric.mem_closedBall,dist_zero_right] using shrink hu hx)
  rw [← mul_sub,norm_mul] at hh
  rw [chord,div_sub' hu.1,norm_div,div_le_iff₀ (norm_pos_iff.mpr hu.1)]
  rw [show exp (U*X) - exp (U*Y) - U*(X-Y) = exp (U*X)-U*X-(exp (U*Y)-U*Y) by ring]
  exact hh.trans_eq (by ring)

structure Apart (X Y : ℂ) : Prop where
  left : ‖X‖ ≤ 128
  right : ‖Y‖ ≤ 128
  size : 1/2^81 ≤ |(X-Y).im|
  ratio : ‖X-Y‖ ≤ 6*|(X-Y).im|

theorem Apart.log (h : Apart X Y) (hu : Tiny U) :
    chord U X Y ∈ Complex.slitPlane ∧ ‖log (chord U X Y)‖ ≤ 64 := by
  have he := (Complex.abs_im_le_norm _).trans (chord_close hu h.left h.right)
  rw [Complex.sub_im,abs_sub_comm] at he
  have hl : 1/2^82 ≤ |(chord U X Y).im| := by
    linarith only [he,h.ratio,h.size,abs_sub_abs_le_abs_sub (X-Y).im (chord U X Y).im]
  have hh : ‖chord U X Y‖ ≤ 512 := by
    rw [chord,norm_div,div_le_iff₀ (norm_pos_iff.mpr hu.1)]
    exact exp_diff hu h.left h.right
  have hp : (0:ℝ) < 1/2^82 := by norm_num
  refine ⟨Or.inr (abs_pos.mp (hp.trans_le hl)),?_⟩
  have hn := hl.trans (Complex.abs_im_le_norm _)
  have ha := Real.log_le_log hp hn
  have hb := Real.log_le_log (hp.trans_le hn) (hh.trans (by norm_num : (512:ℝ) ≤ 2^9))
  rw [Real.log_div one_ne_zero (by positivity),Real.log_pow,Real.log_one] at ha
  rw [Real.log_pow] at hb
  push_cast at ha hb
  have hg : |Real.log ‖chord U X Y‖| ≤ 60 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb,Real.log_two_lt_d9]
  exact (Hol.log_bound _ hg).trans (by norm_num)

end
end VortexM2.Bough
