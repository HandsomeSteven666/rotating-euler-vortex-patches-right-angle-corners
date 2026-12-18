import VortexM2.OrchidCover0
import VortexM2.OrchidCover10

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem late (hm : m ∈ Icc 2 3) : Calyx.Late m (entry m) (rateC m) := by
  intro i hi k hk x hx hs
  obtain ⟨hl,hu⟩ := hi
  obtain ⟨ha,hb⟩ := hk
  interval_cases i <;> norm_num only [Grove.range] at ha hb <;> interval_cases k
  · exact band3_0 hm hx hs
  · exact band3_1 hm hx hs
  · exact band4_1 hm hx hs
  · exact band4_2 hm hx hs
  · exact band4_3 hm hx hs
  · exact band5_3 hm hx hs
  · exact band5_4 hm hx hs
  · exact band5_5 hm hx hs
  · exact band6_5 hm hx hs
  · exact band6_6 hm hx hs
  · exact band7_6 hm hx hs
  · exact band7_7 hm hx hs
  · exact band7_8 hm hx hs
  · exact band8_8 hm hx hs
  · exact band8_9 hm hx hs
  · exact band9_9 hm hx hs

theorem fit2 : Grove.Fit 2 initialNewtonProfile Boxes.u2 (5/10^13) :=
  (Calyx.fit (m:=2) ⟨le_rfl,by decide⟩ (late ⟨le_rfl,by decide⟩)).transfer
    Pollen.profile2 Pollen.rate2

theorem fit3 : Grove.Fit 3 Solo.F Boxes.u3 (2/10^9) :=
  (Calyx.fit (m:=3) ⟨by decide,le_rfl⟩ (late ⟨by decide,le_rfl⟩)).transfer
    Pollen.profile3 Pollen.rate3

structure Models (m : ℕ) (F : ℝ → ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F

theorem two (h : Models 2 initialNewtonProfile) :
    Calyx.Models 2 initialNewtonProfile Boxes.u2 (5/10^13) :=
  ⟨h.nodes,h.before,late (m:=2) ⟨le_rfl,by decide⟩⟩

theorem three (h : Models 3 Solo.F) :
    Calyx.Models 3 Solo.F Boxes.u3 (2/10^9) :=
  ⟨h.nodes,h.before,late (m:=3) ⟨by decide,le_rfl⟩⟩

end
end VortexM2.Orchid
