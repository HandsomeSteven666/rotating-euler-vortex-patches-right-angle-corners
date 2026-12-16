import VortexM2.BoundaryLogRemoved

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {α : ℤ} {η : ℝ}

def compactSum (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  let d := Limit.angle L
  trimmed m F d + (if L ≤ 5 then 0 else long m n F d) + gain m d (F d)*target m α

theorem compact_error (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hl : 1 ≤ L)
    (n : ℕ) (α : ℤ) :
    |assembled m n F α L - compactSum m n F α L| ≤ trimCost := by
  simp only [assembled,compactSum,add_sub_add_right_eq_sub]
  exact removed hm hf (Limit.angle_phase hl)

def CompactBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    let d := Limit.angle L
    |compactSum m n F α L| + trimCost + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_compact (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (h : CompactBands m n F α η) : ModeBands m n F α η := by
  intro i u hu
  have hh := h i u hu
  have he := compact_error hm hf (Limit.angle_ge i.val hu) n α
  dsimp only at hh ⊢
  refine le_trans (add_le_add ?_ le_rfl) hh
  linarith only [he,abs_sub_abs_le_abs_sub
    (assembled m n F α (2^i.val*u)) (compactSum m n F α (2^i.val*u))]

theorem compact_two (h : Boxes.Second)
    (hb : CompactBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000)) :
    Primitive.Bands 2 initialNewtonProfile residualCap :=
  shared_two h ((modes_iff le_rfl Bridge.frame2).mp
    (of_compact ⟨le_rfl,by decide⟩ Bridge.frame2 hb))

theorem compact_three (h : Boxes.Third)
    (hb : CompactBands 3 24 Solo.F Boxes.u3 (239/1000000000000)) :
    Primitive.Bands 3 Solo.F (24/100000000000) :=
  shared_three h ((modes_iff (by decide : 2 ≤ 3) Bridge.frame3).mp
    (of_compact ⟨by decide,le_rfl⟩ Bridge.frame3 hb))

end
end VortexM2.BoundaryLog
