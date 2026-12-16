import VortexM2.BoundaryLogReusable

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ} {α : ℤ} {η : ℝ} {n : ℕ}

def SharedBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    let d := Limit.angle L
    |adjusted m n F α d| + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_shared (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (ha : |areaMean m F-target m α| ≤ slack)
    (h : SharedBands m n F α η) : CutBands m n F η := by
  intro i u hu
  have he := adjusted_error hm hf (Limit.angle_phase (Limit.angle_ge i.val hu)) n ha
  have hh := h i u hu
  dsimp only at hh ⊢
  refine le_trans ?_ hh
  linarith only [he,abs_sub_abs_le_abs_sub
    (approximation m n F (Limit.angle (2^i.val*u))) (adjusted m n F α (Limit.angle (2^i.val*u)))]

theorem mean2 (h : Boxes.Second) : |areaMean 2 initialNewtonProfile-target 2 Boxes.u2| ≤ slack :=
  enclosure (y:=5*Real.pi) le_rfl Atlas.test2
    (by rw [Hol.source,Density.original2];exact Bridge.frame2) ScaleExp.area_two h.1

theorem mean3 (h : Boxes.Third) : |areaMean 3 Solo.F-target 3 Boxes.u3| ≤ slack :=
  enclosure (y:=2*Real.pi) (by decide) Atlas.test3
    (by rw [Hol.source,Density.original3];exact Bridge.frame3) ScaleExp.area_three h.1

theorem shared_two (h : Boxes.Second)
    (hb : SharedBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000)) :
    Primitive.Bands 2 initialNewtonProfile residualCap :=
  two (of_shared le_rfl Bridge.frame2 (mean2 h) hb)

theorem shared_three (h : Boxes.Third)
    (hb : SharedBands 3 24 Solo.F Boxes.u3 (239/1000000000000)) :
    Primitive.Bands 3 Solo.F (24/100000000000) :=
  three (of_shared (by decide) Bridge.frame3 (mean3 h) hb)

end
end VortexM2.BoundaryLog
