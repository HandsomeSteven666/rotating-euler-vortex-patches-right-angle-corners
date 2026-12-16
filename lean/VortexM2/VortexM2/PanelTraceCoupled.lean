import VortexM2.PanelTraceDrift

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hg

theorem Arc.coupled (h : Arc a x d) (hz : ‖Z-d‖ ≤ window d) :
    |(inclination A a x Z).im| ≤ 4/5*|centerPoint a x d-d| := by
  have hv (u : ℝ) (hu : u ∈ Icc x 1) : Velocity A (point a u Z) := by
    rcases hu.2.eq_or_lt with hs|hs
    · rw [hs,point,Complex.ofReal_one,mul_one,sub_add_cancel]
      exact (anchor ht hb hg h.angle hz).1
    have ha : Arc a u d := ⟨h.endpoint,⟨h.openUnit.1.trans_le hu.1,hs⟩,h.angle⟩
    exact (ha.path ht hb hg hz).1
  have he := (convex_Icc x (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (path_im_deriv (hv u hu)).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs];exact h.drift hz (hv u hu))
    (left_mem_Icc.mpr h.openUnit.2.le) (right_mem_Icc.mpr h.openUnit.2.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h.openUnit.2),
    mul_assoc,h.anchor_distance.2,show point a 1 Z = Z by simp [point]] at he
  rwa [inclination,Complex.sub_im]

theorem Arc.wide_away (h : Arc a x d) (hz : ‖Z-d‖ ≤ window d) :
    BoundaryLog.Away (d*(1-x)/8) ((point a x Z-Z).re-(inclination A a x Z).im) := by
  have h1 := h.coupled ht hb hg hz
  have h2 : |(inclination A a x Z).im| ≤ 12*‖Z-d‖ := by
    rw [inclination,Complex.sub_im]
    exact (abs_sub _ _).trans (by linarith only [(anchor ht hb hg h.angle hz).2,
      (h.path ht hb hg hz).2])
  let r := centerPoint a x d-d
  let b := (point a x Z-Z).re-(inclination A a x Z).im
  have he := Complex.abs_re_le_norm ((point a x Z-Z)-((centerPoint a x d-d:ℝ):ℂ))
  rw [difference_move h.openUnit,Complex.sub_re,Complex.ofReal_re] at he
  have hm : |b-r| ≤ ‖Z-d‖*(1-x) + |(inclination A a x Z).im| := by
    unfold b r
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add he le_rfl)
  have hu := mul_le_of_le_one_right (norm_nonneg (Z-d)) (sub_le_self _ h.openUnit.1.le)
  have hh : d*(1-x) ≤ |r| ∧ |r| ≤ 2*Real.pi-d := h.distance
  have hd := hz.trans (window_range h.angle).1
  have hv := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h.openUnit.2.le)
  have hl := abs_sub_abs_le_abs_sub r b
  rw [abs_sub_comm r b] at hl
  change |(inclination A a x Z).im| ≤ 4/5*|r| at h1
  change d*(1-x)/8 ≤ |b| ∧ |b| ≤ 2*Real.pi-d*(1-x)/8
  constructor
  · linarith only [hm,h1,hl,hh.1,hv,abs_nonneg r]
  linarith only [hh.2,abs_sub_abs_le_abs_sub b r,hd,h.angle.1,hm,h2,hu,mul_pos h.angle.1 h.openUnit.1]

end
end VortexM2.PanelTrace
