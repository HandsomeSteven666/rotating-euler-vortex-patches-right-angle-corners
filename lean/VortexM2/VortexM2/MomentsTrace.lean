import VortexM2.MomentsNodes

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def Trace (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Nodes m P G H ε

theorem trace2 (h : Trace 2 P2 initialNewtonProfile Density.h2 residualCap) :
    NearQuad.Trace 2 P2 initialNewtonProfile Density.h2 residualCap := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a2 = P2 := by rw [Hol.source,Density.original2]
  rw [← he] at h ⊢
  exact nodes (M:=5*Real.pi) Atlas.test2 (by rw [he];exact frame2) (by decide) le_rfl h.2

theorem trace3 (h : Trace 3 P3 Solo.F Density.h3 (24/100000000000)) :
    NearQuad.Trace 3 P3 Solo.F Density.h3 (24/100000000000) := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a3 = P3 := by rw [Hol.source,Density.original3]
  rw [← he] at h ⊢
  exact nodes (M:=2*Real.pi) Atlas.test3 (by rw [he];exact frame3) (by decide)
    (by norm_num [residualCap]) h.2

structure Bounds (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε a b : ℝ) : Prop where
  first : |fixedA m G - a| ≤ 4*ε
  second : |fixedB m G H - b| ≤ 10*ε
  values : ∀ j < 176, |NearQuad.evaluate P H a b (Hol.param (RootGrid.node 176 j))| ≤ 70*ε

theorem Bounds.nodes {P : ℝ → ℝ} (hg : Frame P G M) (h : Bounds m P G H ε a b) :
    Nodes m P G H ε := by
  intro j hj
  have he := (abs_add_le _ _).trans (add_le_add (change hg (Hol.param_mem (Hol.interior hj))
    H _ _ _ _ h.first h.second) (h.values j hj))
  rw [sub_add_cancel] at he
  exact he.trans_eq (by ring)

end
end VortexM2.Moments
