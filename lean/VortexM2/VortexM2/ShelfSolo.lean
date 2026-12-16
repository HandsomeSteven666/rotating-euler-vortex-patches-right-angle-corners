import VortexM2.ShelfWeight

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

def major (s : ℝ) := 3/5/(s+1/4)^2 + 9/50

theorem dominates (hs : s ∈ Ioc 0 Real.pi) : |Solo.ratio s| ≤ major s := by
  have hp := hs.1
  have hv : 0 < (s+1/4)^2 := by positivity
  rw [Solo.ratio,abs_div,abs_of_pos (by positivity : 0 < 11*(s+1/4)^2),
    div_le_iff₀ (by positivity),major,add_mul,div_mul_eq_mul_div,
    show (3:ℝ)/5*(11*(s+1/4)^2)/(s+1/4)^2 = 33/5 by field_simp;ring,abs_le]
  constructor <;> linarith only [hp,sq_nonneg s,sq_nonneg (s-2)]

theorem major_int : Integrable major phaseMeasure ∧ (∫ s, major s ∂phaseMeasure) ≤ 3 := by
  have hc : ContinuousOn major (Icc 0 Real.pi) := by
    unfold major
    exact (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun x hx => by have := hx.1;dsimp;positivity)).add continuousOn_const
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) Real.pi_pos.le
  let G (s : ℝ) := 9/50*s-3/5/(s+1/4)
  have hh (s : ℝ) (hs : s ∈ uIcc 0 Real.pi) : HasDerivAt G (major s) s := by
    rw [uIcc_of_le Real.pi_pos.le] at hs
    have hx : s+1/4 ≠ 0 := by linarith only [hs.1]
    convert (((hasDerivAt_id' s).const_mul (9/50)).sub
      ((hasDerivAt_const s ((3:ℝ)/5)).div ((hasDerivAt_id' s).add_const (1/4)) hx)) using 1
    unfold major
    ring
  refine ⟨hi.1,?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi]
  unfold G
  linarith only [Real.pi_lt_d2,show (0:ℝ) ≤ 3/5/(Real.pi+1/4) by positivity]

theorem ratio_int : (∫ s, |Solo.ratio s| ∂phaseMeasure) ≤ 3 :=
  (integral_mono_ae Span.size3.int major_int.1
    ((regular_ae 0).mono fun _ hs => dominates hs.1)).trans major_int.2

end
end VortexM2.Shelf
