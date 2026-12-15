import VortexM2.SharpPlanar

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def peak (v : ℝ) := Real.sqrt (v^2+1/2)

theorem peak_sq (v : ℝ) : (peak v)^2 = v^2+1/2 := Real.sq_sqrt (by positivity)
theorem peak_pos (v : ℝ) : 0 < peak v := Real.sqrt_pos.mpr (by positivity)

theorem slope_sign (hv : 0 < v) (hr : 0 ≤ r) :
    (r ≤ peak v → 0 ≤ slope r v 1) ∧ (peak v ≤ r → slope r v 1 ≤ 0) := by
  let p (x : ℝ) := (x^2+v^2)/2
  have hp (x : ℝ) : 0 < p x := by unfold p; positivity
  have h : slope r v 1 = Real.log (p (r+1)*p (r-1)) - Real.log ((p r)^2) := by
    rw [Real.log_mul (hp _).ne' (hp _).ne',Real.log_pow]
    norm_num [p,ray,slope]
  rw [h]
  have he : p (r+1)*p (r-1) - (p r)^2 = (v^2+1/2-r^2)/2 := by unfold p; ring
  constructor
  · intro ha
    apply sub_nonneg.mpr (Real.log_le_log (pow_pos (hp r) 2) _)
    linarith only [he,peak_sq v,pow_le_pow_left₀ hr ha 2]
  intro ha
  apply sub_nonpos.mpr (Real.log_le_log (mul_pos (hp _) (hp _)) _)
  linarith only [he,peak_sq v,pow_le_pow_left₀ (peak_pos v).le ha 2]

theorem peak_zero (hv : 0 < v) : slope (peak v) v 1 = 0 :=
  le_antisymm ((slope_sign hv (peak_pos v).le).2 le_rfl)
    ((slope_sign hv (peak_pos v).le).1 le_rfl)

theorem peak_le (hr : 0 ≤ r) (hv : 0 < v) : flat r v 1 ≤ flat (peak v) v 1 := by
  rcases le_total r (peak v) with h|h
  · have hh := growth (f := fun _ => 0) (g := fun x => flat x v 1) h (fun x hx =>
      ⟨_,_,hasDerivAt_const _ _,slope_eq hv x _,(slope_sign hv (hr.trans hx.1)).1 hx.2⟩)
    linarith
  have hh := growth (f := fun x => flat x v 1) (g := fun _ => 0) h (fun x hx =>
    ⟨_,_,slope_eq hv x _,hasDerivAt_const _ _,(slope_sign hv ((peak_pos v).le.trans hx.1)).2 hx.1⟩)
  linarith

theorem rescale (r : ℝ) (hv : 0 < v) (hd : 0 < d) :
    flat r v d = d*flat (r/d) (v/d) 1 := by
  have h (x : ℝ) : d*Angle.radial (x/d) (v/d) =
      Angle.radial x v - x * Real.log (d^2) := by
    have e : ((x/d)^2+(v/d)^2)/2 = ((x^2+v^2)/2)/(d^2) := by rw [div_pow,div_pow]; ring
    rw [Angle.radial,Angle.radial,e,Real.log_div (by positivity) (by positivity),
      div_div_div_cancel_right₀ hd.ne']
    field_simp
    ring
  rw [flat,flat,show r/d+1=(r+d)/d by rw [add_div,div_self hd.ne'],
    show r/d-1=(r-d)/d by rw [sub_div,div_self hd.ne']]
  linarith only [h (r+d),h (r-d),h r]

end
end VortexM2.Sharp
