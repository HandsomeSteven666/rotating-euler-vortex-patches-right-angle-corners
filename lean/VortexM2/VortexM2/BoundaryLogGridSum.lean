import VortexM2.BoundaryLogGridPair
import VortexM2.BoundaryLogCompact

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {J : ℂ → ℂ} {α : ℤ} {η : ℝ}

def gridSum (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ)
    (p : Grids (Limit.angle L)) (J : ℂ → ℂ) :=
  let d := Limit.angle L
  p.eval (evalDensity J m F d) + (if L ≤ 5 then 0 else long m n F d) + gain m d (F d)*target m α

theorem grid_error (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hl : 1 ≤ L) (ha : 1/2^300 ≤ Limit.angle L/2^100)
    (p : Grids (Limit.angle L)) (hj : LogApprox J) (he : 0 ≤ e)
    (hq : p.LocalBound (shortDensity m F (Limit.angle L)) e) (n : ℕ) (α : ℤ) :
    |compactSum m n F α L - gridSum m n F α L p J| ≤ 96*Limit.angle L*e + logCost := by
  simp only [compactSum,gridSum,add_sub_add_right_eq_sub]
  have hd := Limit.angle_phase hl
  have hr := p.rounding hj hm hf hd ha
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (p.integrate hm.1 hf hd he hq) hr)

def GridBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ x ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*x
    let d := Limit.angle L
    ∃ (p : Grids d) (e : ℝ) (J : ℂ → ℂ),
      LogApprox J ∧ 0 ≤ e ∧ p.LocalBound (shortDensity m F d) e ∧
      |gridSum m n F α L p J| + (96*d*e+logCost) + trimCost + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_grid (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (h : GridBands m n F α η) : CompactBands m n F α η := by
  intro i x hx
  obtain ⟨p,e,J,hj,he,hq,hh⟩ := h i x hx
  have hg := grid_error hm hf (Limit.angle_ge i.val hx) (band_floor i hx) p hj he hq n α
  dsimp only at hh ⊢
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) hh
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hg)

end
end VortexM2.BoundaryLog
