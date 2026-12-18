import VortexM2.JuniperLeft

open Filter Set
namespace VortexM2.Juniper
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem late_model (hp : Profile m F M) (ht : Aspen.tail t) :
    |slope m t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^75 ∧
    ‖Maple.vector m F (Grove.angle t)-vector m t‖ ≤ 1/2^75 := by
  have hc := (verified hp.order).2
  simp only [right,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := right_close ht hc.1.1.1 hc.1.2
  have hg := right_close ht hc.1.1.2 hc.2
  refine ⟨(abs_sub_le _ _ _).trans ((add_le_add hg (Aspen.slope hp.order ht)).trans
    (by norm_num)),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Aspen.vector hp ht) le_rfl).trans ?_)
  rw [vector,Aspen.linear,Aspen.linear,neg_sub_neg,add_sub_add_right_eq_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change _+|Calyx.value (height m) 120 (loc t)-Aspen.value (Aspen.height m) (Aspen.coord t)| ≤ _
  linarith only [hh]

def Fit (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (64:ℝ) 192,
    |slope m t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^75 ∧
    ‖Maple.vector m F (Grove.angle t)-vector m t‖ ≤ 1/2^75

theorem fit (hp : Profile m F M) : Fit m F := by
  intro t ht
  rcases le_total t 128 with h|h
  · exact early hp ⟨ht.1,h⟩
  exact late_model hp ⟨h,ht.2⟩

theorem two : Fit 2 initialNewtonProfile := fit Aspen.two
theorem three : Fit 3 Solo.F := fit Aspen.three

end
end VortexM2.Juniper
