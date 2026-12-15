import VortexM2.HolNodes

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

theorem check2 (h : Nodes 2 P2 initialNewtonProfile Density.h2 residualCap) :
    Density.Check 2 P2 initialNewtonProfile Density.h2 residualCap := by
  have he : source Density.a2 = P2 := by rw [source,Density.original2]
  rw [← he] at h ⊢
  exact check (Y:=5*Real.pi) Disk.audit2 (by rw [he];exact frame2) short2 (by decide) le_rfl h

theorem check3 (h : Nodes 3 P3 Solo.F Density.h3 (24/100000000000)) :
    Density.Check 3 P3 Solo.F Density.h3 (24/100000000000) := by
  have he : source Density.a3 = P3 := by rw [source,Density.original3]
  rw [← he] at h ⊢
  exact check (Y:=2*Real.pi) Disk.audit3 (by rw [he];exact frame3) short3 (by decide) (by norm_num [residualCap]) h

def Trace (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Nodes m P G H ε

end
end VortexM2.Hol
