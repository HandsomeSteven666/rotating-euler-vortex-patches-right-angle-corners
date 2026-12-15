import VortexM2.PoleLipschitz

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

abbrev CapArc := Icc (9/10*Real.pi) Real.pi

theorem domain (hd : d ∈ CapArc) : d ∈ Ioc 0 Real.pi :=
  ⟨lt_of_lt_of_le (by positivity) hd.1,hd.2⟩

theorem range (hd : d ∈ CapArc) : coord d ∈ Icc 0 (1/10) := by
  refine ⟨(limits ⟨(domain hd).1.le,hd.2⟩).1,?_⟩
  rw [coord,sub_le_comm,le_div_iff₀ Real.pi_pos]
  linarith only [hd.1]

theorem cap_floor (hs : s ∈ Ioc 0 Real.pi) : 925/1000*centerA s ≤ center s := by
  have ha := (half_pos hs.1).le.trans (Wall.qrange ⟨hs.1.le,hs.2⟩).1
  have h := (shape hs).1
  unfold lo at h
  linarith only [h,mul_nonneg ha (sq_nonneg (coord s))]

theorem twice (hd : d ∈ CapArc) : 2876/1000 ≤ 2*center d := by
  have h := cap_floor (domain hd)
  rw [base] at h
  have hx := range hd
  have he := pow_le_pow_left₀ hx.1 hx.2 2
  linarith only [h,mul_le_mul_of_nonneg_left he Real.pi_pos.le,Real.pi_gt_d4]

theorem far (hs : s ∈ Ioc 0 Real.pi) (hd : d ∈ CapArc) (hx : 1/2 ≤ coord s) :
    Bound (95/100) s d := by
  have hp := domain hd
  have ha := range hd
  have hsd : s ≤ d := by
    linarith only [recover d,recover s,mul_le_mul_of_nonneg_left hx Real.pi_pos.le,
      mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le,Real.pi_pos]
  have ht : center d ≤ 929/1000 * centerA d := by
    apply (shape hp).2.trans
    rw [mul_comm (929/1000:ℝ)]
    apply mul_le_mul_of_nonneg_left _
      ((half_pos hp.1).le.trans (Wall.qrange ⟨hp.1.le,hp.2⟩).1)
    unfold hi
    linarith only [pow_le_pow_left₀ ha.1 ha.2 2]
  have hl := cap_floor hs
  apply bound_of_abs
  have hm : Monotone center := Angle.graph_mono Arc.shape4
  rw [abs_of_nonneg (sub_nonneg.mpr (hm hsd)),
    abs_of_nonneg (sub_nonneg.mpr (Wall.qmono ⟨hs.1.le,hs.2⟩ ⟨hp.1.le,hp.2⟩ hsd))]
  rw [base] at hl ht
  rw [base,base]
  linarith only [hl,ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 2) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx 2) Real.pi_pos.le,Real.pi_pos]

end
end VortexM2.Pole
