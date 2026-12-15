import VortexM2.PoleSinc
import VortexM2.PoleRegion

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def width (x : ℝ) := x^4+1/10000
def scale (k x : ℝ) := k^2/4*(1+28/100*width x)
def lift (d s : ℝ) := Real.cosh (center d-center s)-1

theorem scale_nonneg (k x : ℝ) : 0 ≤ scale k x := by unfold scale width; positivity

theorem rad_le (hd : d ∈ CapArc) (x : ℝ) :
    (x-coord d)^2*(x+coord d)^2 ≤ width x := by
  have h := range hd
  unfold width
  linarith only [pow_le_pow_left₀ h.1 h.2 4,sq_nonneg (x*coord d)]

theorem height (hd : d ∈ CapArc) (hs : s ∈ Ioc 0 Real.pi)
    (hk : k ∈ Icc 0 (106/100)) (h : Bound k s d) :
    lift d s ≤ Real.pi^2/2*scale k (coord s)*(coord s-coord d)^2*(coord s+coord d)^2 := by
  let v := center d-center s
  have hv : |v| ≤ 9/5 := by
    have i := Arc.box Arc.shape4 (domain hd)
    have j := Arc.box Arc.shape4 hs
    unfold v center
    rw [abs_le]
    constructor <;> linarith only [i.1,i.2.1,j.1,j.2.1]
  have he := cosh_tight ⟨abs_nonneg _,hv⟩
  rw [Real.cosh_abs,sq_abs,show |v|^4=v^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]] at he
  have hi := mul_le_mul (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2)
    (pow_le_pow_left₀ hk.1 hk.2 2) (sq_nonneg _) (by positivity)
  have hp : Real.pi^2/4*k^2 ≤ 28/10 := by norm_num at hi; linarith only [hi]
  unfold Bound at h
  have h0 : v^2 ≤ 28/10*width (coord s) := by
    apply h.trans
    rw [mul_assoc (Real.pi^2/4*k^2)]
    exact mul_le_mul hp (rad_le hd _) (by positivity) (by norm_num)
  have hw : 0 ≤ 1+28/100*width (coord s) := by unfold width; positivity
  unfold lift scale
  unfold v at he h0
  linarith only [he,mul_le_mul_of_nonneg_right h hw,
    mul_le_mul_of_nonneg_right h0 (sq_nonneg (center d-center s))]

theorem quot {p h : ℝ} (hp : 0 < p) (hg : p = gap (Real.pi*u)) (hu : |u| ≤ 11/10)
    (he : h ≤ Real.pi^2/2*scale k x*u^2*v^2) :
    h/p ≤ scale k x * v^2 * sec u := by
  rw [div_le_iff₀ hp]
  have hi := mul_le_mul_of_nonneg_left (sinc hu)
    (mul_nonneg (scale_nonneg k x) (sq_nonneg v))
  rw [hg]
  linarith only [he,hi]

end
end VortexM2.Pole
