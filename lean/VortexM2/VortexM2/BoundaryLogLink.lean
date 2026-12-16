import VortexM2.BoundaryLogRoom

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def argument (A : Wall.Poly) (m k : ℕ) (x t : ℝ) (Z : ℂ) :=
  1-turn m k (Z+x) ((t:ℂ)-Atlas.graph A Z)
def link (A : Wall.Poly) (m k : ℕ) (x t : ℝ) (Z : ℂ) :=
  Complex.log (argument A m k x t Z)

theorem Lens.depth (h : Lens d s Z) : |Z.im| ≤ 1 := by
  have hl := (Complex.abs_im_le_norm _).trans h.region.close
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hl
  linarith only [hl,h.site.phase.2,Real.pi_lt_four]

theorem Lens.arg_safe (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (ha : 1/2^300 ≤ d/2^100) (hx : Away (room d s) (s+x)) (hy : t ∈ Icc 0 Real.pi) (k : ℕ) :
    argument A m k x t Z ∈ Complex.slitPlane ∧ ‖link A m k x t Z‖ ≤ 320 := by
  apply turn_safe hm ha
  · apply room_shift h.site hx
    simp only [Complex.add_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
    rw [show Z.re+x-(0-(Atlas.graph A Z).im)-(s+x) = Z.re-s+(Atlas.graph A Z).im by ring]
    exact (abs_add_le _ _).trans (h.motion ht hg)
  · simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.sub_re,Complex.ofReal_re]
    have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (Atlas.level ht hg h.region).top)
    have hc := abs_le.mp h.depth
    constructor <;> linarith only [hb.1,hb.2,hc.1,hc.2,hy.1,hy.2,Real.pi_gt_three]

theorem link_holo (h : Lens d s Z) (ha : argument A m k x t Z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (link A m k x t) Z := by
  apply (analyticAt_clog ha).comp (f:=argument A m k x t)
  exact analyticAt_const.sub (turn_holo (analyticAt_id.add analyticAt_const)
    (analyticAt_const.sub (Atlas.graph_holo A h.region)) m k)

theorem link_real (hg : Bridge.Frame (Hol.source A) F M) (hs : s ∈ Ioc 0 Real.pi)
    (ha : argument A m k x t s ∈ Complex.slitPlane) :
    Complex.log ((rad m (F s):ℂ)-Primitive.center m k (s+x) t) =
    (Real.log (rad m (F s)):ℂ)+link A m k x t s := by
  have hn := Complex.slitPlane_ne_zero ha
  unfold link
  unfold argument at hn ⊢
  rw [Atlas.graph_real hg hs,← Complex.ofReal_add] at hn ⊢
  exact turn_log _ _ _ _ _ hn

end
end VortexM2.BoundaryLog
