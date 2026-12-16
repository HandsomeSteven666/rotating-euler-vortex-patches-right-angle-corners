import VortexM2.MomentSumFixed

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open FastQ (reduced a2 b2 a3 b3 ten)
variable {D : ℕ → ℤ}

theorem two (hc : Accurate (Moments.area 2 initialNewtonProfile) C)
    (hd : Accurate (Moments.edge 2 initialNewtonProfile) D)
    (he : passes 2 Density.h2 a2 b2 (total C) (total D) = true) :
    PlaneFit.Fixed 2 initialNewtonProfile Density.h2 residualCap PlaneFit.a2 PlaneFit.b2 := by
  have ht := sufficient hc hd le_rfl (by decide +kernel) Hol.short2 le_rfl he
  rw [show reduced a2 = PlaneFit.a2 by norm_num [reduced,a2,ten,PlaneFit.a2],
      show reduced b2 = PlaneFit.b2 by norm_num [reduced,b2,ten,PlaneFit.b2]] at ht
  exact ht

theorem three (hc : Accurate (Moments.area 3 Solo.F) C)
    (hd : Accurate (Moments.edge 3 Solo.F) D)
    (he : passes 3 Density.h3 a3 b3 (total C) (total D) = true) :
    PlaneFit.Fixed 3 Solo.F Density.h3 (24/100000000000) PlaneFit.a3 PlaneFit.b3 := by
  have ht := sufficient hc hd (by decide) (by decide +kernel) Hol.short3
    (by norm_num [residualCap] : residualCap ≤ 24/100000000000) he
  rw [show reduced a3 = PlaneFit.a3 by norm_num [reduced,a3,ten,PlaneFit.a3],
      show reduced b3 = PlaneFit.b3 by norm_num [reduced,b3,ten,PlaneFit.b3]] at ht
  exact ht

end
end VortexM2.MomentSum
