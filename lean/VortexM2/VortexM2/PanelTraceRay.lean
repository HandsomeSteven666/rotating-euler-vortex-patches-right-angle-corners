import VortexM2.PanelTraceKernel

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def direction (A : Wall.Poly) (m k : ℕ) (a x : ℝ) (Z : ℂ) :=
  turn m k (point a x Z-Z) (inclination A a x Z)

def ray (A : Wall.Poly) (m k : ℕ) (a x : ℝ) (Z : ℂ) :=
  kernel m (Atlas.graph A (point a x Z)) (direction A m k a x Z)

theorem Arc.slit (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 1 ≤ m) (hz : ‖Z-d‖ ≤ tube d) (k : ℕ) :
    1-direction A m k a x Z ∈ Complex.slitPlane :=
  turn_slit hm (half_pos (mul_pos h.angle.1 (sub_pos.mpr h.openUnit.2))) (h.away ht hg hz) k

theorem Arc.height (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hz : ‖Z-d‖ ≤ tube d) :
    -10 ≤ (point a x Z-Z).im + (inclination A a x Z).re := by
  have hl := upper_graph ht hg h.angle (hz.trans_lt (tube_small h.angle.1))
  have hr := h.moving ht hg hz
  have hu := (Complex.abs_im_le_norm _).trans
    ((disk_move (a:=a) h.openUnit hz).trans (tube_small h.angle.1).le)
  have hv := (Complex.abs_im_le_norm _).trans (hz.trans (tube_small h.angle.1).le)
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_le] at hu hv
  have hh := (Complex.abs_re_le_norm _).trans
    ((norm_sub_le _ _).trans (add_le_add hl.2.1 hr.2.1))
  rw [inclination,Complex.sub_im]
  linarith only [hu.1,hv.2,(abs_le.mp hh).1,h.angle.2,Real.pi_lt_four]

theorem ray_le (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 2 ≤ m) (hz : ‖Z-d‖ ≤ tube d) (k : ℕ) :
    ‖ray A m k a x Z‖ ≤ 2^27 :=
  kernel_norm hm (h.moving ht hg hz).2.1 (ratio_size hm k (h.height ht hg hz))

theorem ray_real (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 1 ≤ m) (k : ℕ) :
    (ray A m k a x d).re = value (Primitive.center m k (centerPoint a x d-d) (F d))
      (rad m (evenProfile F (centerPoint a x d))) 1 := by
  have h0 : ‖(d:ℂ)-d‖ ≤ tube d := by rw [sub_self,norm_zero];exact (tube_pos h.angle.1).le
  have hn := Complex.slitPlane_ne_zero (h.slit ht hg hm h0 k)
  unfold ray
  simp only [direction,inclination,point_real,Atlas.graph_real hg h.angle,
    even_graph hg h.interior,← Complex.ofReal_sub (centerPoint a x d) d] at hn ⊢
  exact kernel_real m k _ _ _ hn

end
end VortexM2.PanelTrace
