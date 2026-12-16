import VortexM2.BoundaryLogDiscreteLong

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

def DiscreteBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ x : ℝ, ∀ hx : x ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*x
    let d := Limit.angle L
    |discreteValue m n F α i x hx| + 2101/10^21 + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem of_discrete (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hn : n ≤ 29) (h : DiscreteBands m n F α η) :
    SharedBands m n F α η := by
  intro i x hx
  have he := discrete_error ht hg hm hn α i hx
  have hb := h i x hx
  dsimp only at hb ⊢
  exact le_trans (add_le_add (sub_le_iff_le_add'.mp
    ((abs_sub_abs_le_abs_sub _ _).trans he)) le_rfl) hb

theorem discrete_two (h : Boxes.Second)
    (hb : DiscreteBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact shared_two h (of_discrete (M:=5*Real.pi) Atlas.test2
    (by rw [he];exact Bridge.frame2) ⟨le_rfl,by decide⟩ le_rfl hb)

theorem discrete_three (h : Boxes.Third)
    (hb : DiscreteBands 3 24 Solo.F Boxes.u3 (239/1000000000000)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact shared_three h (of_discrete (M:=2*Real.pi) Atlas.test3
    (by rw [he];exact Bridge.frame3) ⟨by decide,le_rfl⟩ (by decide) hb)

end
end VortexM2.BoundaryLog
