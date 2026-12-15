import VortexM2.FarQuadSum

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

variable {G : ℝ → ℝ} {M ε : ℝ}

def near (F : ℝ → ℝ) :=
  (∫ u in Window.gap..1-Window.gap, F u) + ∫ u in 1+Window.gap..8, F u

def model (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (z : ℝ) :=
  let F := Primitive.sectionAt P z
  near F + quadrature F 8 57 +
    Density.code P H (Density.constA m G) (Density.constEdge m G H) z

theorem budget (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (m : ℕ) (H : Poly) (hz : z ∈ Flat.chart) :
    |Density.model m (Hol.source A) G H z - model m (Hol.source A) G H z| ≤ 1/10^14 := by
  have hi := Window.integrable hg hz
  have hh : 1+Window.gap ∈ Icc 0 R := by constructor <;> norm_num [Window.gap,R]
  have hv : (8:ℝ) ∈ Icc 0 R := by constructor <;> norm_num [R]
  rw [Density.model,Window.samples,(Window.assembled hi).2,Window.middle,
    ← intervalIntegral.integral_add_adjacent_intervals (Window.part hi hh hv)
      (Window.part hi hv ⟨rp.le,le_rfl⟩)]
  unfold model near
  rw [add_sub_add_right_eq_sub,← add_assoc,add_sub_add_left_eq_sub]
  exact tail ha hg hz

def Nodes (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) :=
  ∀ j < 176, |model m P G H (Hol.param (RootGrid.node 176 j))| ≤ 77*ε

theorem nodes (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (hε : residualCap ≤ ε) (h : Nodes m (Hol.source A) G H ε) :
    Hol.Nodes m (Hol.source A) G H ε := by
  intro j hj
  have he := (abs_add_le _ _).trans (add_le_add
    (budget ha hg m H (Hol.param_mem (Hol.interior hj))) (h j hj))
  rw [sub_add_cancel] at he
  unfold residualCap at hε
  linarith only [he,hε]

def Trace (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Nodes m P G H ε

theorem trace2 (h : Trace 2 P2 initialNewtonProfile Density.h2 residualCap) :
    Hol.Trace 2 P2 initialNewtonProfile Density.h2 residualCap := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a2 = P2 := by rw [Hol.source,Density.original2]
  rw [← he] at h ⊢
  exact nodes (M:=5*Real.pi) Disk.audit2 (by rw [he];exact frame2) le_rfl h.2

theorem trace3 (h : Trace 3 P3 Solo.F Density.h3 (24/100000000000)) :
    Hol.Trace 3 P3 Solo.F Density.h3 (24/100000000000) := by
  refine ⟨h.1,?_⟩
  have he : Hol.source Density.a3 = P3 := by rw [Hol.source,Density.original3]
  rw [← he] at h ⊢
  exact nodes (M:=2*Real.pi) Disk.audit3 (by rw [he];exact frame3) (by norm_num [residualCap]) h.2

end
end VortexM2.FarQuad
