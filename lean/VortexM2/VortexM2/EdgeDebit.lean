import VortexM2.EdgePair

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem growth {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u ≤ v) :
    f b - f a ≤ g b - g a := by
  have he : MonotoneOn (fun x => g x - f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      obtain ⟨_,_,hu,hv,_⟩ := h x hx
      exact (hv.sub hu).continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,_,hu,hv,_⟩ := h x (interior_subset hx)
      exact (hv.sub hu).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_,_,hu,hv,hle⟩ := h x (interior_subset hx)
    rw [(hv.sub hu).deriv]
    exact sub_nonneg.mpr hle
  have hh : g a-f a ≤ g b-f b :=
    he (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith

def debit (r v x : ℝ) := x*J r 0 (v+x) - F r 0 (v+x)

theorem debit_eq (hh : t < y) :
    loss r t y = debit r (y-t) t - debit r (y-t) 0 := by
  rw [loss,abs_of_neg (sub_neg.mpr hh),neg_sub,debit,debit,sub_add_cancel,add_zero]
  ring

theorem debit_deriv (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) (hx : 0 ≤ x) :
    HasDerivAt (debit r v) (2*x*curvature r (v+x)) x := by
  have h := add_pos_of_pos_of_nonneg hv hx
  have hy := (hasDerivAt_id' x).const_add v
  have hj := (dmass hr h).comp x hy
  have hf := (dF 0 hr h).comp x hy
  convert (((hasDerivAt_id' x).mul hj).sub hf) using 1
  simp only [Function.comp_apply]
  ring

theorem debit_min (hr : r ∈ Icc 0 Real.pi) (ht : 0 < t) (hh : t < y) :
    t^2*curvature r y ≤ loss r t y := by
  rw [debit_eq hh]
  have he : (fun x => x^2*curvature r y) t - (fun x => x^2*curvature r y) 0 ≤
      debit r (y-t) t - debit r (y-t) 0 := by
    apply growth (f := fun x => x^2*curvature r y) (g := debit r (y-t)) ht.le
    intro x hx
    refine ⟨_,_,(hasDerivAt_pow 2 x).mul_const _,debit_deriv hr (sub_pos.mpr hh) hx.1,?_⟩
    norm_num
    exact mul_le_mul_of_nonneg_left
      (anti hr (by linarith [hx.1]) (by linarith [hx.2])) (mul_nonneg two_pos.le hx.1)
  simpa using he

end
end VortexM2.Edge
