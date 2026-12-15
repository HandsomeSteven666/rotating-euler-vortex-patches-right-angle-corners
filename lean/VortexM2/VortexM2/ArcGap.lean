import VortexM2.ArcBounds

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

/-- Retain the squared half-difference of the translated denominators,
in addition to the tangent bound for their average. -/
theorem log_gap {P Q D E C : ℝ} (hp : 0 < P) (hq : 0 < Q) (hr : 0 < D)
    (he : 0 < E) (hu : E ≤ D) (hc : E^2-P*Q = C^2) :
    2*D*(D-E)+C^2 ≤ D^2*(2*Real.log D-Real.log P-Real.log Q) := by
  have h := Tip.tangent (mul_pos hp hq) (sq_pos_of_pos he)
  rw [Real.log_mul hp.ne' hq.ne',Real.log_pow] at h
  norm_num at h
  have hh : C^2 ≤ E^2*(2*Real.log E-Real.log P-Real.log Q) := by
    linarith only [h,hc]
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg C).trans hh) (sq_pos_of_pos he)
  linarith only [hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hu 2) hn,
    mul_le_mul_of_nonneg_left (Tip.tangent he hr) hr.le]

theorem gap (hd : d ∈ Inner) (hs : Regular d s) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : Tip.err d t y ≤ y*t) :
    2*kernelN s y*(y*t-Tip.err d t y)+(Real.sin s*Real.sin d)^2 ≤
      (kernelN s y)^2*Tip.delta d t s y := by
  obtain ⟨hn,hp,hq⟩ := pos (t := t) (y := y) hd hs
  let E := (kernelDminus d t s y + kernelDplus d t s y)/2
  have hu : E ≤ kernelN s y + Tip.err d t y - y*t := by
    unfold E
    linarith only [Tip.avg (s := s) (d := d) hy ht]
  have he : 0 < E := half_pos (add_pos hp hq)
  have hc : E^2-kernelDminus d t s y*kernelDplus d t s y = (Real.sin s*Real.sin d)^2 := by
    unfold E kernelDminus kernelDplus
    rw [Real.cos_add,Real.cos_sub]
    ring
  have h := log_gap hp hq hn he (by linarith only [hu,ha]) hc
  unfold Tip.delta kernelW
  linarith only [h,mul_le_mul_of_nonneg_left hu hn.le]

end
end VortexM2.Arc
