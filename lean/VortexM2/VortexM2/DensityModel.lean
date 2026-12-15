import VortexM2.DensityInterval

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

def constA (m : ℕ) (G : ℝ → ℝ) := Tail.rate m * Primitive.area m G Tail.cut

def constEdge (m : ℕ) (G : ℝ → ℝ) (H : Poly) :=
  Tail.momentB m G Tail.cut + Real.log Tail.cut - Real.log R - 1 + Real.log 2 -
    Real.log Real.pi - endpoint H (centerZ Tail.cut)

def code (P : ℝ → ℝ) (H : Poly) (a b z : ℝ) :=
  a + polynomial P z + (1-(mellinQ P z)^2)*(b + endpoint H (shift z (Real.log R)))

def model (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (z : ℝ) :=
  (∫ u in (1:ℝ)..2, Window.samples P z u) + code P H (constA m G) (constEdge m G H) z

theorem budget (hg : Frame P G Y) (hv : Certified P H) (m : ℕ) (hz : z ∈ Flat.chart) :
    |Window.model m P G z - model m P G H z| ≤ 3/10^16 := by
  have hs := shift_range hz (le_refl (Real.log R))
  have hi := interval hg hv start_mem ⟨hs.1.le,hs.2.trans (by norm_num)⟩
  have hp := Flat.q_bound hg (show z ∈ Ioc (0:ℝ) (1/80) from ⟨hz.1,hz.2.trans (by norm_num)⟩)
  have hq : |1-(mellinQ P z)^2| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (mellinQ P z),pow_le_pow_left₀ hp.1 hp.2 2]
  have he : Window.model m P G z - model m P G H z =
      (1-(mellinQ P z)^2)*((primitive0 P (shift z (Real.log R)) - primitive0 P (centerZ Tail.cut))
      - (endpoint H (shift z (Real.log R)) - endpoint H (centerZ Tail.cut))) := by
    rw [Window.model,model,code,constEdge,constA,codeB,constB]
    ring
  rw [he,abs_mul]
  exact (mul_le_mul hq hi (abs_nonneg _) (by norm_num)).trans (by norm_num)

def Check (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  ∀ z ∈ Flat.chart, |model m P G H z| ≤ 1499*ε

def Trace (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Check m P G H ε

theorem trace {ε : ℝ} (hg : Frame P G Y) (hv : Certified P H) (he : residualCap ≤ ε)
    (h : Trace m P G H ε) : Window.Trace m P G ε := by
  refine ⟨h.1,?_⟩
  intro z hz
  have hx := (abs_add_le _ _).trans (add_le_add (budget hg hv m hz) (h.2 z hz))
  rw [sub_add_cancel] at hx
  unfold residualCap at he
  linarith only [hx,he]

end
end VortexM2.Density
