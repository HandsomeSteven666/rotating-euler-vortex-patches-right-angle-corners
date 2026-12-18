import VortexM2.GradedProbe

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

open PanelTrace RootGrid
open VortexM2.Lens (schedule)
variable {A : Wall.Poly} {α : ℤ} {ε δ : ℝ}

def level (m i j : ℕ) :=
  locate (schedule.edge i) (schedule.width i) (node (VortexM2.Lens.count m i) j)

theorem level_mem (hi : i < schedule.count) (m j : ℕ) :
    level m i j ∈ Icc (1:ℝ) 128 :=
  locate_mem schedule hi (node_mem _ _)

theorem late (hi : 1010 ≤ i) (m j : ℕ) : 78 ≤ level m i j := by
  have ha := (locate_range (a:=schedule.edge i) (schedule.step i)
    (node_mem (VortexM2.Lens.count m i) j)).1
  exact (show 78 ≤ VortexM2.Lens.edge 1010 by norm_num [VortexM2.Lens.edge]).trans
    ((VortexM2.Lens.edge_mono hi).trans ha)

/-- A sufficient certificate for the existing ShortFit interface.
The previous numerical route remains available without the new guard. -/
def Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  ShortFit.Checked m F ∧ ∃ C : Relay.Cache, Relay.Checked m F C ∧
    ∀ i < schedule.count,
      (∀ j < VortexM2.Lens.count m i, Guard m F (level m i j)) ∧
      Fit (VortexM2.Lens.count m i)
        (probe C m F α ∘ locate (schedule.edge i) (schedule.width i)) ε (δ-2*noise)

theorem Models.transfer (h : Models m F α ε δ) (ht : Atlas.test A = true)
    (hu : Disk.audit A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) : ShortFit.Models m F α ε δ := by
  obtain ⟨hs,C,hc,hw⟩ := h
  refine ⟨hs,C,hc,fun i hi => ?_⟩
  obtain ⟨hv,p,hp,hb,hf⟩ := hw i hi
  refine ⟨p,hp,hb,fun j hj => ?_⟩
  have hl := level_mem hi m j
  have ha := ShortFit.output_error ht hu hg hm hc hs α hl
  have he := output_error ht hu hg hm hc hs α hl (hv j hj)
  rw [abs_sub_comm] at ha
  have hh := (abs_sub_le _ _ _).trans (add_le_add ha he)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (hf j hj)).trans_eq (by ring))

theorem transfer_two (h : Models 2 initialNewtonProfile Boxes.u2 ε δ) :
    ShortFit.Models 2 initialNewtonProfile Boxes.u2 ε δ := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact h.transfer (M:=5*Real.pi) Atlas.test2 Disk.audit2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩

theorem transfer_three (h : Models 3 Solo.F Boxes.u3 ε δ) :
    ShortFit.Models 3 Solo.F Boxes.u3 ε δ := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact h.transfer (M:=2*Real.pi) Atlas.test3 Disk.audit3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩

end
end VortexM2.Graded
