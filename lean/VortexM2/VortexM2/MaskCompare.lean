import VortexM2.MaskDecay

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {D : ℝ → ℝ}

theorem one_side (hx : x ∈ Icc (0:ℝ) 128) (hi : F 0 = 1)
    (hf : ∀ t, HasDerivAt F (D t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 128, 0 ≤ D t+F t+e) (he : 0 ≤ e) :
    Real.exp (-x)-F x ≤ e := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hd (t : ℝ) : HasDerivAt (fun y => Real.exp y*(F y+e))
      (Real.exp t*(D t+F t+e)) t := by
    convert (Real.hasDerivAt_exp t).mul ((hf t).add_const e) using 1
    ring
  have hm : MonotoneOn (fun y => Real.exp y*(F y+e)) (Icc (0:ℝ) 128) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (Real.continuous_exp.mul (hc.add continuous_const)).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (hb t (interior_subset ht))
  have hh := hm (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 128)) hx hx.1
  simp only [Real.exp_zero,hi,one_mul] at hh
  rw [sub_le_iff_le_add',Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos x),mul_comm]
  linarith only [hh,he]

theorem comparison (hx : x ∈ Icc (0:ℝ) 128) (hi : F 0 = 1)
    (hf : ∀ t, HasDerivAt F (D t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 128, |D t+F t| ≤ e) (he : 0 ≤ e) :
    |F x-Real.exp (-x)| ≤ e := by
  have hl := one_side hx hi hf (e:=e)
    (fun t ht => by linarith only [(abs_le.mp (hb t ht)).1]) he
  have hg : (fun t => 2*Real.exp (-t)-F t) 0 = 1 := by norm_num [hi]
  have hd (t : ℝ) : HasDerivAt (fun s => 2*Real.exp (-s)-F s)
      (2*(Real.exp (-t)*(-1))-D t) t :=
    (((hasDerivAt_id' t).neg.exp).const_mul 2).sub (hf t)
  have hu := one_side hx hg hd (e:=e)
    (fun t ht => by linarith only [(abs_le.mp (hb t ht)).2]) he
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

end
end VortexM2.Mask
