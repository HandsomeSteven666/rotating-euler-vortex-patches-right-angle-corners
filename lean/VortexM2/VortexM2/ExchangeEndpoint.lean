import VortexM2.Stage78

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Bridge (P2 P3)
open FastQ

theorem sampled_two : FastQ.Values c2 edges2 residualCap := by
  have he : residualCap = (24:ℝ)/((10^14:ℕ):ℝ) := by norm_num [residualCap]
  rw [he]
  exact Polar.tests (by decide) he.le (fun _ hj => Polar.valid2 hj) Batch.second176

theorem sampled_three : FastQ.Values c3 edges3 (24/100000000000) := by
  rw [show (24:ℝ)/100000000000 = (24:ℝ)/((10^11:ℕ):ℝ) by norm_num]
  exact Polar.tests (by decide) (by norm_num [residualCap]) (fun _ hj => Polar.valid3 hj)
    Batch.third176

theorem endpoint_two (h : Boxes.Second) :
    Moments.Nodes 2 P2 initialNewtonProfile Density.h2 residualCap := by
  have hv := values (ε:=residualCap) le_rfl (H:=Density.h2) (by decide) rows2 sampled_two
  rw [show reduced a2 = PlaneFit.a2 by norm_num [reduced,a2,ten,PlaneFit.a2],
      show reduced b2 = PlaneFit.b2 by norm_num [reduced,b2,ten,PlaneFit.b2]] at hv
  exact PlaneFit.to_nodes Bridge.frame2 Flat.lip2 FastQ.two Hol.short2
    (by rw [abs_le]; norm_num [PlaneFit.b2]) le_rfl (ScaleExp.fixed_two (Boxes.test2 h)) hv

theorem endpoint_three (h : Boxes.Third) :
    Moments.Nodes 3 P3 Solo.F Density.h3 (24/100000000000) := by
  have hε : residualCap ≤ 24/100000000000 := by norm_num [residualCap]
  have hv := values hε (H:=Density.h3) (by decide) rows3 sampled_three
  rw [show reduced a3 = PlaneFit.a3 by norm_num [reduced,a3,ten,PlaneFit.a3],
      show reduced b3 = PlaneFit.b3 by norm_num [reduced,b3,ten,PlaneFit.b3]] at hv
  exact PlaneFit.to_nodes Bridge.frame3 Flat.lip3 FastQ.three Hol.short3
    (by rw [abs_le]; norm_num [PlaneFit.b3]) hε (ScaleExp.fixed_three (Boxes.test3 h)) hv

end
end VortexM2.Exchange
