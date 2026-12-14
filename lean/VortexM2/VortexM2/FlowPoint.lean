import VortexM2.WedgeKernel
import VortexM2.ContactClosure

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

def den (D y : ℝ) := Real.cosh y - 1 + D
def rate (D y : ℝ) := Real.sinh y / den D y
def pen (H J y : ℝ) := y^2/J + y^4/(6*J) + (H^2-y^2)*y^2/(2*J^2)

theorem pos (h : 0 < D) (x : ℝ) : 0 < den D x :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.one_le_cosh _)) h

theorem hyper (hy : 0 ≤ y) : y+y^3/6 ≤ Real.sinh y := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.sinh t-(t+t^3/6))
      (Real.cosh x - (1+x^2/2)) x := by
    convert (Real.hasDerivAt_sinh x).sub
      ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6)) using 1
    norm_num
    ring
  have hm : Monotone (fun t => Real.sinh t-(t+t^3/6)) :=
    monotone_of_hasDerivAt_nonneg hd (fun x => by change 0 ≤ Real.cosh x - (1+x^2/2); linarith [Wedge.cosh_low (v := x)])
  have h := hm hy
  norm_num at h
  linarith

theorem gap (hy : y ∈ Icc 0 H) : (H^2-y^2)/2 ≤ den D H-den D y := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.cosh t - t^2/2) (Real.sinh x-x) x := by
    convert (Real.hasDerivAt_cosh x).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
    norm_num
  have hm : MonotoneOn (fun t => Real.cosh t - t^2/2) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    linarith [hyper h,show 0 ≤ x^3 by positivity]
  have he : Real.cosh y-y^2/2 ≤ Real.cosh H-H^2/2 := hm hy.1 (hy.1.trans hy.2) hy.2
  unfold den
  linarith

theorem penalty (hy : y ∈ Icc 0 H) (h : 0 < D) :
    pen H (den D H) y ≤ y*rate D y := by
  let u := den D y
  let v := den D H
  have hp : 0 < u := pos h _
  have hv : 0 < v := pos h _
  have ht : 0 ≤ H^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ hy.1 hy.2 2)
  have hq : (H^2-y^2)/2 ≤ v-u := gap hy
  have hu : u ≤ v := by linarith
  have h1 : 1/v+(H^2-y^2)/(2*v^2) ≤ 1/u := by
    have hb := mul_le_mul hq hu hp.le (sub_nonneg.mpr hu)
    rw [show 1/v = 2*v/(2*v^2) by field_simp; ring,← add_div,div_le_div_iff₀ (by positivity) hp]
    linarith only [hb]
  have h2 := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp hu)
    (show 0 ≤ y^4/6 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (hyper hy.1) (div_nonneg hy.1 hp.le)
  change y^2/v+y^4/(6*v)+(H^2-y^2)*y^2/(2*v^2) ≤ y*(Real.sinh y/u)
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] at h1 h2 h3 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg y),h2,h3]

theorem linear (m : ℕ) (hx : 0 < H) (hy : y ∈ Icc 0 H) :
    weight m y ≤ 1 - (1-weight m H)/H*y := by
  have hp := div_nonneg hy.1 hx.le
  have hu : y/H ≤ 1 := (div_le_one hx).mpr hy.2
  have hc := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-(2/(m:ℝ))*H))
    (sub_nonneg.mpr hu) hp (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
    Real.exp_zero,show y/H*(-(2/(m:ℝ))*H)=-(2/(m:ℝ))*y by rw [mul_comm (-(2/(m:ℝ))) H,← mul_assoc,div_mul_cancel₀ _ hx.ne',mul_comm]] at hc
  apply hc.trans_eq
  unfold weight
  ring
#print axioms penalty

end
end VortexM2.Flow
