import VortexM2.PanelTraceSubtract

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def evenProfile (F : ℝ → ℝ) (s : ℝ) :=
  if s ≤ Real.pi then F s else F (2*Real.pi-s)

theorem even_left (F : ℝ → ℝ) (hs : s ≤ Real.pi) : evenProfile F s = F s := if_pos hs

theorem even_right (F : ℝ → ℝ) (hs : Real.pi ≤ s) :
    evenProfile F s = F (2*Real.pi-s) := by
  rcases hs.eq_or_lt with he|he
  · subst s
    rw [even_left F le_rfl,show 2*Real.pi-Real.pi=Real.pi by ring]
  exact if_neg (not_le.mpr he)

theorem even_graph (hg : Bridge.Frame (Hol.source A) F M)
    (hs : s ∈ Ioo 0 (2*Real.pi)) : Atlas.graph A s = (evenProfile F s:ℂ) := by
  rcases le_total s Real.pi with h|h
  · rw [even_left F h,Atlas.graph_real hg ⟨hs.1,h⟩]
  have ht : 2*Real.pi-s ∈ Ioc 0 Real.pi :=
    ⟨sub_pos.mpr hs.2,by linarith only [h]⟩
  rw [even_right F h,← Atlas.graph_real hg ht]
  push_cast
  rw [graph_mirror]

theorem row_left (m : ℕ) (F : ℝ → ℝ) (d t : ℝ) (hs : s ≤ Real.pi) :
    row m (evenProfile F) (-d) t s = row m F (-d) t s := by
  rw [row,row,even_left F hs]

theorem row_right (hm : 1 ≤ m) (F : ℝ → ℝ) (d t : ℝ) (hs : Real.pi ≤ s) :
    row m (evenProfile F) (-d) t s = row m F d t (2*Real.pi-s) := by
  rw [row,row,even_right F hs,← orbit_mirror hm (s + -d)]
  rw [show 2*Real.pi-(s + -d) = 2*Real.pi-s+d by ring]

theorem replace_integrable {f g : ℝ → ℝ} (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (he : ∀ x ∈ Icc a b, f x = g x) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  exact hi.congr_fun (fun x hx => he x (Ioc_subset_Icc_self hx)) measurableSet_Ioc

theorem full_int (hm : 1 ≤ m) (hf : Bridge.Frame P F y) (ht : 0 ≤ t) (d : ℝ) :
    IntervalIntegrable (row m (evenProfile F) (-d) t) volume 0 (2*Real.pi) := by
  have hi (x : ℝ) : IntervalIntegrable (row m F x t) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr (row_int hf m x ht)
  have hh := ((hi d).comp_sub_left (2*Real.pi)).symm
  rw [sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring] at hh
  exact (replace_integrable Real.pi_pos.le (hi (-d))
    (fun _ hs => (row_left m F d t hs.2).symm)).trans
    (replace_integrable (by linarith only [Real.pi_pos]) hh
      (fun _ hs => (row_right hm F d t hs.1).symm))

end
end VortexM2.PanelTrace
