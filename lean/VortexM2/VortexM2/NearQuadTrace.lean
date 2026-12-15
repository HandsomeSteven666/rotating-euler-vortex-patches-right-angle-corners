import VortexM2.NearQuadAssemble

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

variable {G : ℝ → ℝ} {M ε : ℝ}

def localSum (F : ℝ → ℝ) := total F + FarQuad.quadrature F 8 57

def evaluate (P : ℝ → ℝ) (H : Poly) (a b z : ℝ) :=
  localSum (Primitive.sectionAt P z) + Density.code P H a b z

def model (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (z : ℝ) :=
  evaluate P H (Density.constA m G) (Density.constEdge m G H) z

theorem budget (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (m : ℕ) (H : Poly) (hz : z ∈ Flat.chart) :
    |FarQuad.model m (Hol.source A) G H z - model m (Hol.source A) G H z| ≤ 6/10^14 := by
  unfold FarQuad.model model evaluate localSum
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact assembled ha hg hz

theorem combined (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (m : ℕ) (H : Poly) (hz : z ∈ Flat.chart) :
    |Density.model m (Hol.source A) G H z - model m (Hol.source A) G H z| ≤ 7/10^14 := by
  exact (abs_sub_le _ _ _).trans ((add_le_add (FarQuad.budget ha hg m H hz)
    (budget ha hg m H hz)).trans (by norm_num))

def Nodes (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) :=
  ∀ j < 176, |model m P G H (Hol.param (RootGrid.node 176 j))| ≤ 76*ε

theorem nodes (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (hε : residualCap ≤ ε) (h : Nodes m (Hol.source A) G H ε) :
    FarQuad.Nodes m (Hol.source A) G H ε := by
  intro j hj
  have he := (abs_add_le _ _).trans (add_le_add
    (budget ha hg m H (Hol.param_mem (Hol.interior hj))) (h j hj))
  rw [sub_add_cancel] at he
  unfold residualCap at hε
  linarith only [he,hε]

def Trace (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Nodes m P G H ε

theorem trace2 (h : Trace 2 P2 initialNewtonProfile Density.h2 residualCap) :
    FarQuad.Trace 2 P2 initialNewtonProfile Density.h2 residualCap := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a2 = P2 := by rw [Hol.source,Density.original2]
  rw [← he] at h ⊢
  exact nodes (M:=5*Real.pi) Disk.audit2 (by rw [he];exact frame2) le_rfl h.2

theorem trace3 (h : Trace 3 P3 Solo.F Density.h3 (24/100000000000)) :
    FarQuad.Trace 3 P3 Solo.F Density.h3 (24/100000000000) := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a3 = P3 := by rw [Hol.source,Density.original3]
  rw [← he] at h ⊢
  exact nodes (M:=2*Real.pi) Disk.audit3 (by rw [he];exact frame3) (by norm_num [residualCap]) h.2

end
end VortexM2.NearQuad
