import VortexM2.BoundaryLogLink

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


def baseRadius (A : Wall.Poly) (m : ℕ) (Z : ℂ) :=
  Complex.exp (-(Atlas.graph A Z/m))

theorem baseRadius_real (hg : Bridge.Frame (Hol.source A) F M) (hs : s ∈ Ioc 0 Real.pi)
    (m : ℕ) : baseRadius A m s = (rad m (F s):ℂ) := by
  rw [baseRadius,Atlas.graph_real hg hs,Primitive.rad,Complex.ofReal_exp]
  push_cast
  rfl

theorem baseRadius_size (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 2 ≤ m) :
    ‖baseRadius A m Z‖ ≤ 9 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (Atlas.level ht hg h.region).top)
  rw [baseRadius,Complex.norm_exp,Complex.neg_re,Complex.div_natCast_re]
  have he : -((Atlas.graph A Z).re/m) ≤ (2:ℝ) := by
    rw [neg_le,le_div_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hb.1]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 2).trans (by norm_num)

def sheet (A : Wall.Poly) (m k : ℕ) (u : ℂ) (x t : ℝ) (Z : ℂ) :=
  let r := baseRadius A m Z
  let c := turn m k Z 0
  (r^2-(u*c)^2)*(link A m k x t Z - link A m k 0 0 Z) - (1-u)*c*(r+c)

theorem sheet_real (hg : Bridge.Frame (Hol.source A) F M) (hs : s ∈ Ioc 0 Real.pi)
    (ha : argument A m k x t s ∈ Complex.slitPlane) (hb : argument A m k 0 0 s ∈ Complex.slitPlane)
    (hu : Primitive.center m k (s+x) t = u*polarUnit (Orbit.angle m k s)) :
    sheet A m k u x t s = piece u (polarUnit (Orbit.angle m k s)) (rad m (F s)) := by
  have h1 := link_real hg hs ha
  have h2 := link_real hg hs hb
  rw [hu] at h1
  rw [add_zero,Orbit.center_eq] at h2
  have h3 : turn m k s 0 = polarUnit (Orbit.angle m k s) := by
    simpa only [Complex.ofReal_zero,Orbit.center_eq] using turn_real m k s 0
  simp only [sheet,baseRadius_real hg hs,h3,piece,delta,h1,h2,add_sub_add_left_eq_sub]

theorem sheet_holo (h : Lens d s Z) (ha : argument A m k x t Z ∈ Complex.slitPlane)
    (hb : argument A m k 0 0 Z ∈ Complex.slitPlane) (u : ℂ) :
    AnalyticAt ℂ (sheet A m k u x t) Z := by
  have hr : AnalyticAt ℂ (baseRadius A m) Z := by
    unfold baseRadius
    simp only [div_eq_mul_inv]
    exact ((Atlas.graph_holo A h.region).mul analyticAt_const).neg.cexp
  have hc : AnalyticAt ℂ (fun W => turn m k W 0) Z :=
    turn_holo analyticAt_id analyticAt_const _ _
  exact (((hr.pow 2).sub ((analyticAt_const.mul hc).pow 2)).mul
    ((link_holo h ha).sub (link_holo h hb))).sub
    ((analyticAt_const.mul hc).mul (hr.add hc))

end
end VortexM2.BoundaryLog
