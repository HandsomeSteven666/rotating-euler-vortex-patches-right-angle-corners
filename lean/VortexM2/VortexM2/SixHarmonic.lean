import VortexM2.SixColumn

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def harmonic (a b c s : ℝ) := 2*(a*Real.cos (2*s)-b*Real.cos s+c)
def primitive (a b c s : ℝ) := a*Real.sin (2*s)-2*b*Real.sin s+2*c*s

theorem harm_int (a b c x z : ℝ) :
    IntervalIntegrable (harmonic a b c) volume x z := by
  have h : Continuous (harmonic a b c) := by unfold harmonic; fun_prop
  exact h.intervalIntegrable _ _

theorem harm_eq (a b c x z : ℝ) : (∫ s in x..z, harmonic a b c s) =
    primitive a b c z - primitive a b c x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (harm_int _ _ _ _ _)
  intro s _
  have h := (Real.hasDerivAt_sin (2*s)).comp s ((hasDerivAt_id' s).const_mul 2)
  convert (((h.const_mul a).sub ((Real.hasDerivAt_sin _).const_mul (2*b))).add
    ((hasDerivAt_id' _).const_mul (2*c))) using 1
  unfold harmonic
  ring

abbrev across := harmonic (-4/10) (1/10) (-136/100)
abbrev earlyRay (k : ℝ) := harmonic ((99/100-6/10*k^2)/2) (92/100+3/2*k) (-765/1000)
abbrev lateRay (k : ℝ) := harmonic (65/100) (65/100*k) 0

theorem across_eq (s : ℝ) : across s = 2*midBound (Real.cos s) := by
  rw [across,harmonic,Real.cos_two_mul,midBound]
  ring

theorem early_eq (hk : 0 ≤ k) (s : ℝ) : earlyRay k s = 2*endBound k (-Real.cos s) := by
  rw [earlyRay,harmonic,Real.cos_two_mul,endBound,drive,if_pos hk,Q]
  ring

theorem late_eq (k s : ℝ) :
    lateRay k s = 2*(65/100*(2*(-Real.cos s)^2-1+k*(-Real.cos s))) := by
  rw [lateRay,harmonic,Real.cos_two_mul]
  ring

theorem late_int (d : ℝ) : (∫ s in d..Real.pi, lateRay (Real.cos d) s) = 0 := by
  rw [lateRay,harm_eq,primitive,primitive,Real.sin_two_mul,Real.sin_two_mul,Real.sin_pi]
  ring

end
end VortexM2.Six
