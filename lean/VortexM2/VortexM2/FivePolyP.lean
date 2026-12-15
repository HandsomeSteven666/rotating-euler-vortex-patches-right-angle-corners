import VortexM2.FivePrimitive

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def PFlux (x : ℝ) := (4968996/1000000) + (-1332916/1000000)*x^1 + (564318/1000000)*x^2 + (-144934/1000000)*x^3
def RFlux (x : ℝ) := (9937992/5000000) + (-9330412/5000000)*x^1 + (6771816/5000000)*x^2 + (-2463878/5000000)*x^3
def DFlux : Wall.Poly := [62008,-607580,2558596,-4307938,2463878]

theorem boundFlux (hx : x ∈ Icc 0 1) :
    RFlux x * (1+x) ≤ 2 := by
  have h : Wall.scan DFlux 0 10 10 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val DFlux x = 5000000 * ((2) - RFlux x*(1+x)) := by
    norm_num [DFlux,Wall.val,RFlux]
    ring
  linarith only [hh,he]

theorem integralFlux (hl : 0 ≤ l) (hu : l ≤ u) :
    weight 5 l * PFlux (rho l) - weight 5 u * PFlux (rho u) ≤ mass l u (kernelU Real.pi) := by
  apply from_poly Barrier.ui (R := RFlux) (by unfold RFlux;fun_prop) _ _ hl hu
  · intro y
    apply d_poly ((((hasDerivAt_const (rho y) (4968996/1000000:ℝ)).add ((hasDerivAt_pow 1 (rho y)).const_mul (-1332916/1000000:ℝ))).add ((hasDerivAt_pow 2 (rho y)).const_mul (564318/1000000:ℝ))).add ((hasDerivAt_pow 3 (rho y)).const_mul (-144934/1000000:ℝ)))
    norm_num [PFlux,RFlux]
    ring
  intro y hy
  have hp : 0 < rho y := Real.exp_pos _
  rw [flux_id,le_div_iff₀ (by positivity)]
  exact boundFlux (rho_range hy)

end
end VortexM2.Five
