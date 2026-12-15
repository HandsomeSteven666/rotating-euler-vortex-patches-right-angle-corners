import VortexM2.FivePrimitive

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def PGrad (x : ℝ) := (-625/1000000) + (1233437/1000000)*x^1 + (-2133004/1000000)*x^2 + (1639448/1000000)*x^3 + (-502126/1000000)*x^4
def RGrad (x : ℝ) := (-1250/5000000) + (8634059/5000000)*x^1 + (-25596048/5000000)*x^2 + (27870616/5000000)*x^3 + (-11046772/5000000)*x^4
def DGrad : Wall.Poly := [1250,1369691,-10302379,23016601,-4410991,-24875484,5269700,11046772]

theorem boundGrad (hx : x ∈ Icc 0 1) :
    RGrad x * ((1+x)^3) ≤ 2*x*(1-x) := by
  have h : Wall.scan DGrad 0 10 10 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val DGrad x = 5000000 * ((2*x*(1-x)) - RGrad x*((1+x)^3)) := by
    norm_num [DGrad,Wall.val,RGrad]
    ring
  linarith only [hh,he]

theorem integralGrad (hl : 0 ≤ l) (hu : l ≤ u) :
    weight 5 l * PGrad (rho l) - weight 5 u * PGrad (rho u) ≤ mass l u tilt := by
  apply from_poly tilt_cont (R := RGrad) (by unfold RGrad;fun_prop) _ _ hl hu
  · intro y
    apply d_poly (((((hasDerivAt_const (rho y) (-625/1000000:ℝ)).add ((hasDerivAt_pow 1 (rho y)).const_mul (1233437/1000000:ℝ))).add ((hasDerivAt_pow 2 (rho y)).const_mul (-2133004/1000000:ℝ))).add ((hasDerivAt_pow 3 (rho y)).const_mul (1639448/1000000:ℝ))).add ((hasDerivAt_pow 4 (rho y)).const_mul (-502126/1000000:ℝ)))
    norm_num [PGrad,RGrad]
    ring
  intro y hy
  have hp : 0 < rho y := Real.exp_pos _
  rw [tilt_id,le_div_iff₀ (by positivity)]
  exact boundGrad (rho_range hy)

end
end VortexM2.Five
