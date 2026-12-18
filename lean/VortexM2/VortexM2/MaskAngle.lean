import VortexM2.MaskExponential

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

/-- Round toward smaller angles so every approximated point remains in
the original phase interval, even at t = 0. -/
def angle (t : ℝ) := Real.pi * ((1-1/2^148)*approx t)

structure Near (s h : ℝ) : Prop where
  domain : s ∈ Ioc 0 Real.pi
  pos : 0 < h
  le : h ≤ s
  gap : s-h ≤ s/2^146

theorem near (ht : t ∈ Icc (0:ℝ) 128) : Near (Grove.angle t) (angle t) := by
  have hh := abs_le.mp (relative ht)
  have hp := Real.exp_pos (-t)
  have hs : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hu : (1-1/2^148)*approx t ≤ Real.exp (-t) := by
    linarith only [hh.2,hp]
  have hd : Real.exp (-t)-(1-1/2^148)*approx t ≤ Real.exp (-t)/2^146 := by
    linarith only [hh.1,hp]
  rw [Grove.angle,angle]
  refine ⟨⟨mul_pos Real.pi_pos hp,mul_le_of_le_one_right Real.pi_pos.le hs⟩,
    mul_pos Real.pi_pos (by linarith only [hd,hp]),
    mul_le_mul_of_nonneg_left hu Real.pi_pos.le,?_⟩
  rw [← mul_sub,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hd Real.pi_pos.le

theorem Near.power (hh : Near s h) (n : ℕ) :
    0 ≤ 1-(h/s)^n ∧ 1-(h/s)^n ≤ n/2^146 := by
  have hp := hh.domain.1
  have hv := div_pos hh.pos hp
  have hu := (div_le_one hp).mpr hh.le
  have he : 1-h/s ≤ 1/2^146 := by
    nth_rw 1 [← div_self hp.ne']
    rw [← sub_div,div_le_iff₀ hp]
    exact hh.gap.trans_eq (by ring)
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hv.le hu),?_⟩
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hb := mul_le_mul_of_nonneg_left he (pow_nonneg hv.le n)
    have hc : (h/s)^n ≤ 1 := pow_le_one₀ hv.le hu
    rw [pow_succ,Nat.cast_succ]
    linarith only [hb,hc,ih]

end
end VortexM2.Mask
