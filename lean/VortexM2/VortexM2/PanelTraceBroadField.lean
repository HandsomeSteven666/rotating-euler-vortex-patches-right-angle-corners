import VortexM2.PanelTraceCoupled

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hg

theorem broad_field (h : Arc a x d) (hm : m ∈ Icc 2 3) (hz : ‖Z-d‖ ≤ window d) :
    AnalyticAt ℂ (fun W => field A m a W x) Z ∧ ‖field A m a Z x‖ ≤ 2^29 := by
  have hl := (anchor ht hb hg h.angle hz).1
  have hr := (h.path ht hb hg hz).1
  have hn : 1 ≤ m := le_trans (by decide) hm.1
  have hcut (k : ℕ) : 1-direction A m k a x Z ∈ Complex.slitPlane :=
    turn_slit hn (div_pos (mul_pos h.angle.1 (sub_pos.mpr h.openUnit.2)) (by norm_num))
      (h.wide_away ht hb hg hz) k
  constructor
  · refine Finset.analyticAt_sum (Finset.range m) (fun k _ => ?_)
    have hp : AnalyticAt ℂ (point a x) Z :=
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add analyticAt_const
    have hf := hr.holo.comp hp
    exact kernel_holo m hf (turn_holo (hp.sub analyticAt_id) (hl.holo.sub hf) m k) (hcut k)
  have hu := Complex.abs_im_le_norm ((point a x Z-Z)-((centerPoint a x d-d:ℝ):ℂ))
  rw [difference_move h.openUnit,Complex.sub_im,Complex.ofReal_im,sub_zero] at hu
  have hv := mul_le_of_le_one_right (norm_nonneg (Z-d)) (sub_le_self _ h.openUnit.1.le)
  have hh := (Complex.abs_re_le_norm _).trans
    ((norm_sub_le _ _).trans (add_le_add hl.top hr.top))
  have hs : -10 ≤ (point a x Z-Z).im + (inclination A a x Z).re := by
    rw [inclination]
    linarith only [(abs_le.mp hu).1,(abs_le.mp hh).1,hv,hz,(window_range h.angle).2,Real.pi_lt_four]
  have he (k : ℕ) : ‖ray A m k a x Z‖ ≤ 2^27 :=
    kernel_norm hm.1 hr.top (ratio_size hm.1 k hs)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hc : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  linarith only [hc]

end
end VortexM2.PanelTrace
