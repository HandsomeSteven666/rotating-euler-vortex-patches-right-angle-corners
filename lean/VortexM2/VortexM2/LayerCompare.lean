import VortexM2.LayerPoly
import VortexM2.LayerGap

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

def slope (x : ℝ) := 8/10*x+702/1000*x^2+300/1000*x^3+90/1000*x^4+42/1000*x^5

theorem loss_deriv (x : ℝ) : HasDerivAt lossPoly (slope x) x := by
  convert ((((((hasDerivAt_pow 2 x).const_mul (4/10)).add
    ((hasDerivAt_pow 3 x).const_mul (234/1000))).add
    ((hasDerivAt_pow 4 x).const_mul (75/1000))).add
    ((hasDerivAt_pow 5 x).const_mul (18/1000))).add
    ((hasDerivAt_pow 6 x).const_mul (7/1000))) using 1
  unfold slope
  norm_num
  ring

theorem slope_cmp (hx : x ∈ Icc 0 (8/5)) :
    Real.exp x*(8/10*x-x^2/10) ≤ slope x := by
  have hp := hx.1
  have h : 0 ≤ 8/10*x-x^2/10 := by
    linarith only [mul_le_mul_of_nonneg_right hx.2 hp,hp]
  apply (mul_le_mul_of_nonneg_right (exp4 hx) h).trans
  unfold slope coverExp
  linarith only [sq_nonneg x,pow_nonneg hp 4,pow_nonneg hp 5,pow_nonneg hp 6]

theorem compare (ht : t ∈ Ioc 0 (8/5)) :
    1-lossPoly t ≤ Real.exp t*(1-t+t^2/10) := by
  have h := Edge.growth (f := fun x => -lossPoly x)
    (g := fun x => Real.exp x*(1-x+x^2/10)) ht.1.le (by
      intro x hx
      refine ⟨_,_,(loss_deriv x).neg,(Real.hasDerivAt_exp x).mul
        (((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const _)),?_⟩
      norm_num
      linarith only [slope_cmp (x := x) ⟨hx.1,hx.2.trans ht.2⟩])
  dsimp only at h
  rw [show lossPoly 0 = 0 by norm_num [lossPoly],Real.exp_zero] at h
  linarith only [h]

theorem exp_side (hm : 1 ≤ m) (hu : m ≤ 8) (hd : d ∈ Ioc 0 Real.pi)
    (ht : Cell.bot m d ∈ Ioc 0 (8/5)) :
    Real.exp (-(Cell.bot m d))*Real.cos d ≤ 1-height m (Cell.bot m d) := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  refine (cos_room hd).trans ((sub_le_sub_left (room_bot hd ht.1.le) 1).trans
    ((compare ht).trans ?_))
  exact mul_le_mul_of_nonneg_left (by linarith only [height_gap hm hu ht]) (Real.exp_pos _).le

end
end VortexM2.Layer
