import VortexM2.BirchFormula

open Filter Set
namespace VortexM2.Birch
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Bud (power series basis folded weight)

def price : ℤ := 64*10^31
def verify (a h p : Poly) :=
  decide (a.length ≤ 128) && decide (h.length ≤ 128) &&
  decide (Density.mass h ≤ 3*price) && decide (Frond.gradCost 0 h ≤ 8*price) &&
  decide (weight 7 p ≤ 3*price) &&
  Block.test field 0 0 (Block.plus field (formula a) ((Frond.cheb field 127 h).scale (-1))) &&
  Block.test field 0 0 (Block.plus field (folded field 2 power 7 p)
    ((Frond.cheb field 127 h).scale (-64)))

structure Model (a h p : Poly) : Prop where
  size : h.length ≤ 128
  mass : Density.mass h ≤ 3*price
  cost : Frond.gradCost 0 h ≤ 8*price
  bound : weight 7 p ≤ 3*price
  original : ∀ x ∈ Icc (0:ℝ) 1,
    (terms 0 h).eval (2*x-1) = (price:ℝ)*kernel (Hol.source a) x
  mapped : ∀ x ∈ Icc (0:ℝ) 1,
    series (fun j => basis j (2*x-1)) 7 p = (price:ℝ)*kernel (Hol.source a) x

variable {H p₀ : Poly}

theorem inner (hx : x ∈ Icc (0:ℝ) 1) : 2*x-1 ∈ Icc (-1:ℝ) 1 := by
  constructor <;> linarith only [hx.1,hx.2]

theorem identify (hv : verify A H p₀ = true) : Model A H p₀ := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨ha,hh⟩,hm⟩,hc⟩,hw⟩,h₁⟩,h₂⟩ := hv
  have hp := Frond.exact_cheb field (D:=127) hh
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (terms 0 H).eval (2*x-1) = (price:ℝ)*kernel (Hol.source A) x := by
    have hf := ((formula_ok ha).plus (hp.scale (-1))).bound h₁ (inner hx)
    rw [show (2*x-1+1)/2 = x by ring,abs_le] at hf
    unfold price
    push_cast at hf ⊢
    linarith only [hf.1,hf.2]
  refine ⟨hh,hm,hc,hw,he,fun x hx => ?_⟩
  have hf := ((Bud.folded_ok Bud.power_ok 7 p₀).plus
    (hp.scale (-64))).bound h₂ (inner hx)
  rw [he x hx,abs_le] at hf
  push_cast at hf
  linarith only [hf.1,hf.2]

theorem price_pos : (0:ℝ) < price := by norm_num [price]

theorem size_kernel (ha : Model A H p₀) (hx : x ∈ Icc (0:ℝ) 1) :
    |kernel (Hol.source A) x| ≤ 3 := by
  have hm : (Density.mass H:ℝ) ≤ 3*price := by exact_mod_cast ha.mass
  have hh := (Sepal.bound H 0 (inner hx)).trans hm
  rw [ha.original _ hx,abs_mul,abs_of_pos price_pos,mul_comm _ (|_|)] at hh
  exact le_of_mul_le_mul_right hh price_pos

end
end VortexM2.Birch
