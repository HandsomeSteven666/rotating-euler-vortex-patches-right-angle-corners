import VortexM2.BoundaryLogSeparation
import VortexM2.BoundaryLogSlit

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def ratio (u c : ℂ) (r : ℝ) := (1-u)*c/((r:ℂ)-c)

structure Small (u c : ℂ) (r : ℝ) : Prop where
  ne : (r:ℂ)-c ≠ 0
  size : ‖ratio u c r‖ ≤ 1/4
  phase : delta u c r = Complex.log (1+ratio u c r)

theorem supported {u : ℂ} (hr : 0 ≤ r) (ha : 0 < a)
    (hh : ∀ x : ℝ, 0 ≤ x → a ≤ ‖(x:ℂ)-c‖)
    (hu : ‖(1-u)*c‖ ≤ a/4) : Small u c r := by
  have hd := ha.trans_le (hh r hr)
  refine ⟨norm_pos_iff.mp hd,?_,?_⟩
  · rw [ratio,norm_div,div_le_iff₀ hd]
    linarith only [hu,hh r hr]
  have h1 : ‖(1-u)*c‖ < ‖(r:ℂ)-c‖ := by linarith only [hu,ha,hh r hr]
  have h2 : ((r:ℂ)-c).re < 0 → ‖(1-u)*c‖ < |((r:ℂ)-c).im| := by
    rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
    intro hl
    have he := hh c.re (by linarith only [hr,hl])
    have hn : ‖(c.re:ℂ)-c‖ ≤ |c.im| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [norm_sq,sq_abs,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    linarith only [he,hn,hu,ha]
  unfold delta ratio
  rw [show (r:ℂ)-u*c = (r:ℂ)-c+(1-u)*c by ring]
  exact small_shift h1 h2

theorem small_of_far {u : ℂ} (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi)
    (hfar : 96*d ≤ s) (hu : ‖1-u‖ ≤ 6*d/m) (k : ℕ) (hr : 0 ≤ r) :
    Small u (polarUnit (Orbit.angle m k s)) r := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine supported hr (div_pos hs.1 (mul_pos (by norm_num : (0:ℝ)<4) hp))
    (fun _ hx => separation hm hs k hx) ?_
  rw [norm_mul,polarUnit_norm,mul_one]
  apply hu.trans
  rw [show s/(4*m)/4 = s/16/m by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  exact div_le_div_of_nonneg_right (by linarith only [hfar]) hp.le

end
end VortexM2.BoundaryLog
