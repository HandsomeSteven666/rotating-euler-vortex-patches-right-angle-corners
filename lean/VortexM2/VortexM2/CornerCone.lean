import VortexM2.CornerBounds

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem cost (hd : d ∈ Zone) : Real.cosh (old d)-1 ≤ 6/10*d^2 := by
  have ht := (target hd).2
  have h := (size (Arc.phase (inner hd))).1
  linarith only [Tip.cosh_small ⟨h,by linarith only [ht,small hd]⟩,
    pow_le_pow_left₀ h ht 2,sq_nonneg d]

theorem local_box (hs : s ∈ Ioc 0 Real.pi) (hu : s ≤ 1/100) :
    95/100*s^2 ≤ kernelN s (old s) ∧
    kernelN s (old s) ≤ 501/1000*(s^2+(old s)^2) ∧
    Real.cosh (old s) ≤ 1001/1000 := by
  obtain ⟨hy,h',_⟩ := size hs
  have hp := hs.1
  have hh := Tip.cosh_small ⟨hy,by linarith only [hu,h']⟩
  have hx := short ⟨hp,hu⟩
  unfold kernelN
  refine ⟨?_,?_,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) hx 2,
      Wedge.cosh_low (old s),Tip.cos_small ⟨hp,hu⟩,sq_nonneg s]
  · linarith only [hh,one_sub_cos_le_quad s,sq_nonneg s]
  linarith only [hh,pow_le_pow_left₀ hy (show old s ≤ 1/50 by linarith) 2]

theorem error (hd : d ∈ Zone) (hs : s ∈ Ioc 0 Real.pi) :
    Tip.err d (old d) (old s) ≤ 40*d^2 ∧
    (s ≤ 1/100 → Tip.err d (old d) (old s) ≤ 13/10*d^2) := by
  have hx : Real.cosh (old s) ≤ 60 := by
    have h := size hs
    have he := Real.exp_le_exp.mpr (show old s ≤ (4:ℕ)*1 by norm_num; linarith [h.2.2])
    rw [Real.exp_nat_mul] at he
    rw [Real.cosh_eq]
    linarith only [he,pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)]
  have hh := sub_nonneg.mpr (Real.one_le_cosh (old d))
  unfold Tip.err
  constructor
  · linarith only [cost hd,one_sub_cos_le_quad d,mul_le_mul_of_nonneg_right hx hh,sq_nonneg d]
  intro hu
  linarith only [cost hd,one_sub_cos_le_quad d,sq_nonneg d,
    mul_le_mul_of_nonneg_right (local_box hs hu).2.2 hh]

theorem step (hd : d ∈ Zone) (hs : Regular d s) :
    2*old s*old d - 2*Tip.err d (old d) (old s) ≤
      kernelN s (old s)*Tip.delta d (old d) s (old s) := by
  obtain ⟨hn,hp,hq⟩ := Arc.pos (y := old s) (t := old d) (inner hd) hs
  unfold Tip.delta kernelW
  linarith only [Tip.tangent hp hn,Tip.tangent hq hn,
    Tip.avg (s := s) (d := d) (size hs.1).1 (size (Arc.phase (inner hd))).1]

end
end VortexM2.Corner
