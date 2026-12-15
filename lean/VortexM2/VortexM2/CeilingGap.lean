import VortexM2.CeilingCusp

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem surplus (hd : d ∈ Zone) (hs : Regular d s) (hy : 0 ≤ y) (ht : 0 ≤ t)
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
  have h := Arc.log_gap hp hq hn he (by linarith only [hu,ha]) hc
  unfold Tip.delta kernelW
  linarith only [h,mul_le_mul_of_nonneg_left hu hn.le]

theorem sin_product (hd : d ∈ Zone) (hs : 0 < s) (hu : s ≤ 3/10) :
    96/100*s^2*d^2 ≤ (Real.sin s*Real.sin d)^2 := by
  have h0 := hd.1
  have hd' : 999/1000*d ≤ Real.sin d := by
    linarith only [sin_cubic_lower h0.le,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h0.le hd.2 2) h0.le,h0]
  have h := mul_le_mul (Arc.sin_bound hs hu) hd' (by positivity)
    ((show 0 ≤ 985/1000*s by positivity).trans (Arc.sin_bound hs hu))
  linarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (s*d)]

theorem narrow (hs : s ∈ Ioc 0 (1/4)) :
    Real.cosh (old s) ≤ 1115/1000 ∧
      159/100*kernelN s (old s) ≤ 2*old s*s := by
  have hp := hs.1
  have h := source_box hs
  have hy := hp.trans_le h.1
  have he : (old s)^2 ≤ 215/1000 := by
    linarith only [pow_le_pow_left₀ hy.le h.2 2,pow_le_pow_left₀ hp.le hs.2 2]
  have hh : Real.cosh (old s)-1 ≤ 53/100*(old s)^2 := by
    linarith only [Tip.cosh_sq hy.le,mul_le_mul_of_nonneg_right he
      (sub_nonneg.mpr (Real.one_le_cosh (old s))),sq_nonneg (old s)]
  refine ⟨by linarith only [he,hh],?_⟩
  unfold kernelN
  linarith only [hh,one_sub_cos_le_quad s,
    mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_right h.2 hp.le,sq_nonneg s]

theorem loss_bound (hd : d ∈ Zone) (hs : s ∈ Ioc 0 (1/4)) :
    Tip.err d (old d) (old s) ≤ 113/100*old d*d := by
  have ht := zone_box hd
  have hp := hd.1
  have h0 := hp.trans_le ht.1
  have hh := Tip.cosh_small (z := old d) ⟨h0.le,by linarith [ht.2,hd.2]⟩
  have he : Real.cosh (old s)*(Real.cosh (old d)-1) ≤ 56/100*(old d)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (narrow hs).1
      (sub_nonneg.mpr (Real.one_le_cosh (old d))),hh,sq_nonneg (old d)]
  unfold Tip.err
  linarith only [he,one_sub_cos_le_quad d,mul_nonneg (sub_nonneg.mpr ht.1)
    (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_right ht.2 hp.le,sq_nonneg d]

end
end VortexM2.Ceiling
