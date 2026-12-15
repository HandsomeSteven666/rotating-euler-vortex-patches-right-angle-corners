import VortexM2.AtlasMass

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

variable {G : ℝ → ℝ} {M : ℝ}

def flux (m : ℕ) (A : Poly) (ξ : ℝ) (Z : ℂ) :=
  graph A Z*Atlas.mass m Z (ξ*graph A Z)

def edge (m : ℕ) (A : Poly) (Z : ℂ) := Atlas.mass m Z (graph A Z) - 1

theorem flux_bound (ht : test A = true) (hg : Frame (Hol.source A) G M) (hm : 2 ≤ m)
    (hz : Region c Z) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℂ (flux m A ξ) Z ∧ ‖flux m A ξ Z‖ ≤ 10000 := by
  have he := level ht hg hz
  have hc := he.scale hξ
  have hp := hz.phase.1
  refine ⟨(graph_holo A hz).mul (mass_holo m hz (f:=fun U => ξ*graph A U)
    (analyticAt_const.mul (graph_holo A hz)) hc),?_⟩
  rw [flux,norm_mul]
  refine (mul_le_mul he.size (mass_bound hm hz hc) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hp]

theorem edge_bound (ht : test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (hz : Region c Z) :
    AnalyticAt ℂ (edge m A) Z ∧ ‖edge m A Z‖ ≤ 4500/c := by
  have he := level ht hg hz
  have hp := hz.phase.1
  refine ⟨(mass_holo m hz (graph_holo A hz) he).sub analyticAt_const,?_⟩
  unfold edge
  refine (norm_sub_le _ _).trans ((add_le_add (mass_bound hm hz he) le_rfl).trans ?_)
  rw [norm_one,div_add_one hp.ne',div_le_div_iff_of_pos_right hp]
  linarith only [hz.phase.2,Real.pi_lt_four]

theorem flux_real (hg : Frame (Hol.source A) G M) (hc : c ∈ Ioc 0 Real.pi)
    (m : ℕ) (ξ : ℝ) :
    flux m A ξ c = Complex.ofReal (G c*Tail.mass m c (ξ*G c)) := by
  rw [flux,graph_real hg hc,← Complex.ofReal_mul,mass_real,Complex.ofReal_mul]

theorem edge_real (hg : Frame (Hol.source A) G M) (hc : c ∈ Ioc 0 Real.pi) (m : ℕ) :
    edge m A c = (Tail.edge m c (G c):ℂ) := by
  rw [edge,graph_real hg hc,mass_real,Tail.edge,Complex.ofReal_sub,Complex.ofReal_one]

end
end VortexM2.Atlas
