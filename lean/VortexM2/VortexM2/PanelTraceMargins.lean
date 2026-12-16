import VortexM2.PanelTraceInclination

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem Arc.variation (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hz : ‖Z-d‖ ≤ tube d) :
    |(point a x Z-Z).re-(inclination A a x Z).im-(centerPoint a x d-d)| ≤
      min |centerPoint a x d-d| d / 2 := by
  have hd := h.angle.1
  have he := Complex.abs_re_le_norm ((point a x Z-Z)-((centerPoint a x d-d:ℝ):ℂ))
  rw [difference_move h.openUnit,Complex.sub_re,Complex.ofReal_re] at he
  have hu := mul_le_of_le_one_right (norm_nonneg (Z-d)) (sub_le_self _ h.openUnit.1.le)
  rw [sub_right_comm,show min |centerPoint a x d-d| d / 2 = min (|centerPoint a x d-d|/2) (d/2) by
    rcases le_total |centerPoint a x d-d| d with h1|h1
    · rw [min_eq_left h1,min_eq_left (by linarith only [h1])]
    rw [min_eq_right h1,min_eq_right (by linarith only [h1])]]
  refine (abs_sub _ _).trans (le_min ?_ ?_)
  · rcases lt_or_ge |centerPoint a x d-d| (disk d/4) with hl|hl
    · have hb := mul_le_mul_of_nonneg_right (hz.trans (tube_small hd).le)
        (sub_nonneg.mpr h.openUnit.2.le)
      linarith only [he,hb,h.distance.1,h.gap_pos,h.small_im ht hg hl hz]
    linarith only [he,hu,h.im_bound ht hg hz,hz,hl,tube_le hd,disk_pos hd]
  linarith only [he,hu,h.im_bound ht hg hz,hz,tube_small hd,hd]

theorem Arc.away (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hz : ‖Z-d‖ ≤ tube d) :
    Away (d*(1-x)/2) ((point a x Z-Z).re-(inclination A a x Z).im) := by
  let b := (point a x Z-Z).re-(inclination A a x Z).im
  let r := centerPoint a x d-d
  have ht1 : |b-r| ≤ |r|/2 :=
    (h.variation ht hg hz).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have ht2 : |b-r| ≤ d/2 :=
    (h.variation ht hg hz).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hs := abs_sub_abs_le_abs_sub r b
  rw [abs_sub_comm r b] at hs
  have hh : d*(1-x) ≤ |r| ∧ |r| ≤ 2*Real.pi-d := h.distance
  change d*(1-x)/2 ≤ |b| ∧ |b| ≤ 2*Real.pi-d*(1-x)/2
  constructor
  · linarith only [hh.1,hs,ht1]
  linarith only [hh.2,abs_sub_abs_le_abs_sub b r,ht2,mul_pos h.angle.1 h.openUnit.1]

theorem turn_slit (hm : 1 ≤ m) (ha : 0 < a) (hx : Away a (X.re-Y.im)) (k : ℕ) :
    1-turn m k X Y ∈ Complex.slitPlane := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let b := rad m (X.im+Y.re)
  have hb : 0 < b := Real.exp_pos _
  have hc : Clear (a*b/(4*m)) (1-turn m k X Y) := by
    intro u hu
    rw [turn_split,← add_sub_right_comm,← Complex.ofReal_one,← Complex.ofReal_add]
    exact orbit_gap hm ha hx hb.le (by linarith only [hu]) k
  exact hc.slit (by rw [sub_self,norm_zero];positivity)

end
end VortexM2.PanelTrace
