import VortexM2.ShelfDirect
import VortexM2.ShelfProfile
import VortexM2.ShelfMass

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis

theorem principal2 (hd : d ∈ Region 2) (hi : Clip.SourceInt 2 Scalar.old d) :
    direct 2 Scalar.old d ≤ |d*Scalar.total 2 Scalar.old d| * (3/4) := by
  have hp := direct_bound le_rfl Prism.two hi (target2 hd) source2 (fun _ => near2 hd)
  norm_num [cost] at hp
  have he : 0 ≤ (159/100*endpointWeight d-931/100)*(3/4) -
      (131/10+((210:ℝ)/100+3/20)+17/100*endpointWeight d) := by
    linarith only [weight2 hd]
  linarith only [hp,mul_le_mul_of_nonneg_right he (sq_nonneg d),
    mul_le_mul_of_nonneg_left (mass2 hd) hd.1.le,le_abs_self (d*Scalar.total 2 Scalar.old d)]

theorem principal3 (hd : d ∈ Region 3) (hi : Clip.SourceInt 3 Solo.F d) :
    direct 3 Solo.F d ≤ |d*Scalar.total 3 Solo.F d| * (21/25) := by
  have hp := direct_bound (by decide) Prism.three hi (target3 hd) source3
    (fun _ hs => by linarith only [near3 hd hs,hs.1])
  norm_num [cost] at hp
  have he : 0 ≤ (194/100*endpointWeight d-5)*(21/25) -
      (131/10+((575:ℝ)/100+3/20)+17/100*endpointWeight d) := by
    linarith only [weight3 hd]
  linarith only [hp,mul_le_mul_of_nonneg_right he (sq_nonneg d),
    mul_le_mul_of_nonneg_left (mass3 Ridge.data3 hd) hd.1.le,
    le_abs_self (d*Scalar.total 3 Solo.F d)]

end
end VortexM2.Shelf
