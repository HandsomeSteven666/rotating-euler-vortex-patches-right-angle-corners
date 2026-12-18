import VortexM2.CloverDirect

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open PanelTrace

theorem two (hc : Boxes.Second) (h : Grove.Close 2 initialNewtonProfile) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  have hm : 2 ∈ Icc (2:ℕ) 3 := ⟨le_rfl,by decide⟩
  exact Grove.bands (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2) hm
    (mean2 hc) h
    Petal.remote2 (Orchid.fit2.direct hm) (by norm_num [residualCap]) (by norm_num [residualCap])

theorem three (hc : Boxes.Third) (h : Grove.Close 3 Solo.F) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  have hm : 3 ∈ Icc (2:ℕ) 3 := ⟨by decide,le_rfl⟩
  exact Grove.bands (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3) hm
    (mean3 hc) h
    Petal.remote3 (Orchid.fit3.direct hm) (by norm_num) (by norm_num)

end
end VortexM2.Clover
