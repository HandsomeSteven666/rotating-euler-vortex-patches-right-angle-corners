import VortexM2.SharpRatio

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def ray (v x : ℝ) := Real.log ((x^2+v^2)/2)
def flat (r v d : ℝ) :=
  Angle.radial (r+d) v + Angle.radial (r-d) v - 2*Angle.radial r v

theorem jump_le (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) (hx : x ∈ Icc 0 Real.pi) :
    jump r v x ≤ ray v (r+x) - ray v (r-x) := by
  have h := ratio_anti (a := |r-x|) (b := r+x) hv (abs_nonneg _)
    (by linarith [hr.2,hx.2]) (abs_le.mpr ⟨by linarith [hr.1],by linarith [hx.1]⟩)
  rw [show kernelN |r-x| v = kernelN (r-x) v by rw [kernelN,kernelN,Real.cos_abs],
    sq_abs,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have ha := kernelN_angle_pos hv.ne' (r+x)
  have hb := kernelN_angle_pos hv.ne' (r-x)
  rw [jump,ray,ray,← Real.log_div ha.ne' hb.ne',← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hb (by positivity)]
  linarith only [h]

theorem gain_le (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) (hd : d ∈ Ioc 0 Real.pi) :
    gainA r v d ≤ flat r v d := by
  have hh := growth (f := gainA r v) (g := flat r v) hd.1.le (by
    intro x hx
    refine ⟨_,ray v (r+x)-ray v (r-x),dg r hv x,?_,jump_le hr hv ⟨hx.1,hx.2.trans hd.2⟩⟩
    have i := (Angle.radial_deriv (r+x) hv.ne').comp x ((hasDerivAt_id' x).const_add r)
    have j := (Angle.radial_deriv (r-x) hv.ne').comp x ((hasDerivAt_id' x).const_sub r)
    unfold flat ray
    convert (i.add j).sub_const (2*Angle.radial r v) using 1
    ring)
  rw [zero_gain,show flat r v 0 = 0 by simp [flat]; ring] at hh
  simpa using hh

def slope (r v d : ℝ) := ray v (r+d) + ray v (r-d) - 2*ray v r

theorem slope_eq (hv : 0 < v) (r d : ℝ) :
    HasDerivAt (fun x => flat x v d) (slope r v d) r := by
  have i := (Angle.radial_deriv (r+d) hv.ne').comp r ((hasDerivAt_id' r).add_const d)
  have j := (Angle.radial_deriv (r-d) hv.ne').comp r ((hasDerivAt_id' r).sub_const d)
  unfold flat slope ray
  convert (i.add j).sub ((Angle.radial_deriv r hv.ne').const_mul 2) using 1
  ring

end
end VortexM2.Sharp
