import VortexM2.WedgeComplete
import VortexM2.FlowComplete
import VortexM2.TipComplete

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

/-- Two-sided log difference estimate from the arithmetic and geometric means. -/
theorem mean {p q : ℝ} (hq : 0 < q) (hle : q ≤ p) :
    2*(p-q) ≤ (p+q)*(Real.log p-Real.log q) ∧
    ∃ g : ℝ, 0 < g ∧ g^2=p*q ∧ g*(Real.log p-Real.log q) ≤ p-q ∧
      g*Real.sinh ((Real.log p-Real.log q)/2) = (p-q)/2 := by
  let g := Real.exp ((Real.log p+Real.log q)/2)
  let u := (Real.log p-Real.log q)/2
  have hp := hq.trans_le hle
  have h : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hq hle)) two_pos.le
  have hg : 0 < g := Real.exp_pos _
  have h1 : g*Real.exp u = p := by
    unfold g u
    rw [← Real.exp_add,show (Real.log p+Real.log q)/2+(Real.log p-Real.log q)/2 =
      Real.log p by ring,Real.exp_log hp]
  have h2 : g*Real.exp (-u) = q := by
    unfold g u
    rw [← Real.exp_add,show (Real.log p+Real.log q)/2+-((Real.log p-Real.log q)/2) =
      Real.log q by ring,Real.exp_log hq]
  have hs : g*Real.sinh u = (p-q)/2 := by rw [Real.sinh_eq]; linarith only [h1,h2]
  have hc : g*Real.cosh u = (p+q)/2 := by rw [Real.cosh_eq]; linarith only [h1,h2]
  have hu := sinh_box_bound h (abs_of_nonneg h).le
  rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)] at hu
  have hl : u ≤ Real.sinh u := by linarith only [Flow.hyper h,pow_nonneg h 3]
  have he : Real.log p-Real.log q = 2*u := by unfold u; ring
  refine ⟨?_,g,hg,?_,?_,hs⟩
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_left hu hg.le,hs,congrArg (fun s => s*u) hc]
  · unfold g
    rw [sq,← Real.exp_add,add_halves,Real.exp_add,Real.exp_log hp,Real.exp_log hq]
  rw [he]
  linarith only [hs,mul_le_mul_of_nonneg_left hl hg.le]

theorem diff (r x v : ℝ) :
    kernelN (r+x) v-kernelN (r-x) v=2*Real.sin r*Real.sin x := by
  rw [kernelN,kernelN,Real.cos_add,Real.cos_sub]
  ring

theorem pair (hr : r ∈ Icc 0 Real.pi) (hx : x ∈ Icc 0 Real.pi) (hv : 0 < v) :
    2*Real.sin r*Real.sin x ≤ (Real.cosh v-Real.cos r*Real.cos x)*jump r v x ∧
    ∃ g : ℝ, 0 < g ∧ g^2=kernelN (r+x) v*kernelN (r-x) v ∧
      g*jump r v x ≤ 2*Real.sin r*Real.sin x ∧
      g*Real.sinh (jump r v x/2) = Real.sin r*Real.sin x := by
  have h : kernelN (r-x) v ≤ kernelN (r+x) v := by
    rw [← sub_nonneg,diff]
    exact mul_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2))
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  obtain ⟨hh,g,hg,he,hu,hs⟩ := mean (kernelN_angle_pos hv.ne' _) h
  rw [diff] at hh hu hs
  have ha : kernelN (r+x) v+kernelN (r-x) v=2*(Real.cosh v-Real.cos r*Real.cos x) := by
    rw [kernelN,kernelN,Real.cos_add,Real.cos_sub]; ring
  rw [ha] at hh
  unfold jump
  exact ⟨by linarith only [hh],g,hg,he,hu,by linarith only [hs]⟩

end
end VortexM2.Edge
