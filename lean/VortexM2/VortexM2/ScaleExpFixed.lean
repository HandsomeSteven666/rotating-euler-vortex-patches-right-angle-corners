import VortexM2.ScaleExpPacket

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

theorem accurate_area {A : Wall.Poly} {F : ℝ → ℝ}
    (hg : ∀ s ∈ Icc Tail.cut Real.pi, ∀ n, GlobalQ.Close s n → Good m F A s n) :
    MomentSum.Accurate (Moments.area m F) (area A m) := by
  intro s hs n hn
  have h := hg s hs n hn
  have ht := Orbit.Values.estimates h
  exact ⟨upgrade hs ht.1.1 (area_err h),ht.1.2⟩

theorem area_two :
    MomentSum.Accurate (Moments.area 2 initialNewtonProfile) (area Density.a2 2) :=
  accurate_area (fun _ hs _ hn => two hs hn)

theorem area_three :
    MomentSum.Accurate (Moments.area 3 Solo.F) (area Density.a3 3) :=
  accurate_area (fun _ hs _ hn => three hs hn)

open MomentSum (passes total)

def test2 := passes 2 Density.h2 FastQ.a2 FastQ.b2
  (total (area Density.a2 2)) (total (edge Density.a2 2))

def test3 := passes 3 Density.h3 FastQ.a3 FastQ.b3
  (total (area Density.a3 3)) (total (edge Density.a3 3))

theorem fixed_two (ht : test2 = true) :
    PlaneFit.Fixed 2 initialNewtonProfile Density.h2 residualCap PlaneFit.a2 PlaneFit.b2 :=
  MomentSum.two area_two edge_two ht

theorem fixed_three (ht : test3 = true) :
    PlaneFit.Fixed 3 Solo.F Density.h3 (24/100000000000) PlaneFit.a3 PlaneFit.b3 :=
  MomentSum.three area_three edge_three ht

end
end VortexM2.ScaleExp
