import VortexM2.BoundaryLogFits

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


variable {α : ℤ} {η : ℝ}

def WidthBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ x ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*x
    let d := Limit.angle L
    ∃ p : Grids d, p.Fits ∧
      |gridSum m n F α L p snapped| + (ruleCost+logCost) + trimCost + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_width (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (h : WidthBands m n F α η) : GridBands m n F α η := by
  apply of_discs
  intro i x hx
  obtain ⟨p,hp,he⟩ := h i x hx
  have hd := Limit.angle_phase (Limit.angle_ge i.val hx)
  exact ⟨p,snapped,snapped_ok,p.cover_of_fits ht hg hm hd (band_floor i hx) hp,he⟩

theorem width_two (h : WidthBands 2 n initialNewtonProfile α η) :
    GridBands 2 n initialNewtonProfile α η := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact of_width (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2) ⟨le_rfl,by decide⟩ h

theorem width_three (h : WidthBands 3 n Solo.F α η) : GridBands 3 n Solo.F α η := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact of_width (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3) ⟨by decide,le_rfl⟩ h

end
end VortexM2.BoundaryLog
