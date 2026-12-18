import VortexM2.SapChange
import VortexM2.BoughModels

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Graded (Samples Smooth windows place table table_error level level_mem)
open BoundaryLog
open PanelTrace RootGrid
open VortexM2.Lens (schedule)
variable {Q : Bank} {α : ℤ} {ε δ : ℝ}

def lookup (Q : Bank) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) (i : ℕ) (x : ℝ) :=
  let d := Limit.angle L
  (table m i x+longValue Q m F d+gain m d (F d)*target m α)/(4*Real.pi*L)

theorem lookup_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F Q) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128)
    (hs : Samples m F) (hr : Smooth m F)
    (hi : i < windows.count) (hx : x ∈ Icc (-1:ℝ) 1) (heq : place i x = L) :
    |normalized m F α L - lookup Q m F α L i x| ≤ noise := by
  have huv : 0 < L := zero_lt_one.trans_le hl.1
  have hd := Limit.angle_phase hl.1
  have he := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hh : Real.log (Real.pi/Limit.angle L) = L-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at he
  have hp := table_error hm.1 hg hs hr hi hx
  rw [heq] at hp
  have hr := long_error ht hg hm hc hd (angle_lower hl.2)
  rw [normalized,lookup]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*L),div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ (adjusted m 24 F α (Limit.angle L)) _).trans
    ((add_le_add he ?_).trans (noise_bound hm.2 hl.1))
  rw [BoundaryLog.separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hp hr).trans (by norm_num [farCost]))


def Full (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  Samples m F ∧ Smooth m F ∧ ∃ Q : Bank, Checked m F Q ∧
    ∀ i < schedule.count, ∃ p : List ℤ, p.length ≤ VortexM2.Lens.count m i ∧
      (Density.mass p:ℝ) ≤ ε*10^19 ∧
      ∀ j < VortexM2.Lens.count m i, ∃ k < windows.count, ∃ x ∈ Icc (-1:ℝ) 1,
        place k x = level m i j ∧
        |lookup Q m F α (level m i j) k x -
          PanelTrace.polynomial 0 p (node (VortexM2.Lens.count m i) j)| ≤ δ-2*noise

theorem Full.transfer (h : Full m F α ε δ) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) :
    VortexM2.Lens.Models m F α ε δ := by
  obtain ⟨hs,hr,Q,hc,hw⟩ := h
  intro i hi
  obtain ⟨p,hp,hb,hf⟩ := hw i hi
  refine ⟨p,hp,hb,fun j hj => ?_⟩
  obtain ⟨k,hk,x,hx,heq,hv⟩ := hf j hj
  have hl := level_mem hi m j
  have ha := VortexM2.Lens.node_error ht hg hm α hl
  have he := lookup_error ht hg hm hc α hl hs hr hk hx heq
  rw [abs_sub_comm] at ha
  have hh := (abs_sub_le _ _ _).trans (add_le_add ha he)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hv).trans_eq (by ring))


def Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  Samples m F ∧ Bough.Before m F ∧ ∃ Q : Bank, Checked m F Q ∧
    ∀ i < schedule.count, ∃ p : List ℤ, p.length ≤ VortexM2.Lens.count m i ∧
      (Density.mass p:ℝ) ≤ ε*10^19 ∧
      ∀ j < VortexM2.Lens.count m i, ∃ k < windows.count, ∃ x ∈ Icc (-1:ℝ) 1,
        place k x = level m i j ∧
        |lookup Q m F α (level m i j) k x -
          PanelTrace.polynomial 0 p (RootGrid.node (VortexM2.Lens.count m i) j)| ≤ δ-2*noise

theorem full (h : Models m F α ε δ)
    (he : ∀ {i}, 7 ≤ i → i < 9 → Graded.Remainder (Graded.actual m F i))
    (hl : Graded.Remainder (Graded.actual m F 9)) : Full m F α ε δ := by
  refine ⟨h.1,Crown.smooth ?_ hl,h.2.2⟩
  intro i hi
  rcases lt_or_ge i 7 with hh|hh
  · exact h.2.1 i hh
  · exact he hh hi

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 ε δ) :
    VortexM2.Lens.Models 2 initialNewtonProfile Boxes.u2 ε δ := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact (full h Bough.middle_two Crown.last_two).transfer
    (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2) ⟨le_rfl,by decide⟩

theorem three (h : Models 3 Solo.F Boxes.u3 ε δ) :
    VortexM2.Lens.Models 3 Solo.F Boxes.u3 ε δ := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact (full h Bough.middle_three Crown.last_three).transfer
    (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3) ⟨by decide,le_rfl⟩

end
end VortexM2.Sap
