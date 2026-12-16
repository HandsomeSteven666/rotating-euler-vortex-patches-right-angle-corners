import VortexM2.PanelTraceDerivative
import VortexM2.PanelTraceWindow

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

structure Velocity (A : Wall.Poly) (Z : ℂ) : Prop where
  holo : AnalyticAt ℂ (Atlas.graph A) Z
  top : ‖Atlas.graph A Z‖ ≤ 4
  speed : ‖deriv (Atlas.graph A) Z‖ ≤ 6
  drift : |(deriv (Atlas.graph A) Z).im| ≤ 2/5

theorem velocity_upper (ht : Atlas.test A = true) (hb : bends A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioc 0 Real.pi) (hw : ‖Z-s‖ ≤ window d)
    (hq : ‖Z-s‖ ≤ if d ≤ 1/512 then s/16 else s/200) : Velocity A Z := by
  obtain ⟨hr,hz⟩ := window_region hs hw hq
  obtain ⟨hu,hv⟩ := response_bound ht hb (Bridge.zmem hs) hz
  have he := (graph_complex_deriv A hr.control.1 hr.control.2.1).deriv
  let W := 1-Z/(Real.pi:ℂ)
  have hdif : ‖W-((1-s/Real.pi:ℝ):ℂ)‖ ≤ 1/200 := by
    unfold W
    push_cast
    rw [sub_sub_sub_cancel_left,← sub_div,norm_div,norm_sub_rev,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos]
    linarith only [hw,(window_range hd).2]
  have hi := (Complex.abs_im_le_norm _).trans hdif
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hw1 : ‖W‖ ≤ 201/200 := by
    have he := norm_sub_le_norm_sub_add_norm_sub W ((1-s/Real.pi:ℝ):ℂ) 0
    rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hs.2))] at he
    linarith only [he,hdif,div_pos hs.1 Real.pi_pos]
  refine ⟨Atlas.graph_holo A hr,(Atlas.level ht hg hr).top,?_,?_⟩
  · rw [he,norm_mul]
    exact (mul_le_mul hw1 hu (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [he,Complex.mul_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((Complex.abs_re_le_norm _).trans hw1) hv (abs_nonneg _)
    (by norm_num)) (mul_le_mul hi ((Complex.abs_re_le_norm _).trans hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)

end
end VortexM2.PanelTrace
