import VortexM2.BirchModels

open Filter Set
namespace VortexM2.Aspen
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

open Frond (Circle)

def width := 1536
def den (x : ℝ) := 162+34*x
def arg (x : ℝ) := 2*(1/den x)-1
def scale := Frond.cheb width 1 [81,17]
def input := Frond.cheb width 1 [-80,-17]

theorem lower (hx : x ∈ Icc (-1:ℝ) 1) : 128 ≤ den x := by
  rw [den]
  linarith only [hx.1]

theorem positive (hx : x ∈ Icc (-1:ℝ) 1) : 0 < den x :=
  lt_of_lt_of_le (by norm_num) (lower hx)

theorem inside (hx : x ∈ Icc (-1:ℝ) 1) : 1/den x ∈ Icc (0:ℝ) 1 :=
  ⟨(one_div_pos.mpr (positive hx)).le,(div_le_one (positive hx)).mpr
    (le_trans (by norm_num) (lower hx))⟩

theorem local_congr {u : Block} (hf : Exact width u F)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, F x = G x) : Exact width u G := by
  obtain ⟨p,hp,hm,hv⟩ := hf
  refine ⟨p,hp,hm,fun x z hz => ?_⟩
  have hb := norm_add_le z z⁻¹
  rw [hz.coord,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,
    norm_inv,hz.norm,inv_one] at hb
  have hx : x ∈ Icc (-1:ℝ) 1 := abs_le.mp (by linarith only [hb])
  rw [hv _ _ hz,he x hx]

theorem scale_ok : Exact width scale den := by
  apply (Frond.exact_cheb width (D:=1) (p₀:=[81,17]) (by decide)).congr
  intro x
  norm_num [terms,← chebEval_eq_poly,chebEval,den]
  ring

def symbol (i : ℕ) (x : ℝ) := den x^i*chebEval i (arg x)

theorem input_ok : Exact width input (symbol 1) := by
  apply local_congr (Frond.exact_cheb width (D:=1) (p₀:=[-80,-17]) (by decide))
  intro x hx
  have he : den x*(2*(1/den x)-1) = 2-den x := by
    have hh := (positive hx).ne'
    field_simp
  simp only [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    ← chebEval_eq_poly,Polynomial.eval_zero,chebEval,symbol,pow_one,arg,he]
  rw [den]
  push_cast
  ring

def advance (u v : Block) :=
  Block.plus width ((input.times v).scale 2) (((scale.times scale).times u).scale (-1))

theorem next {u v : Block} (hu : Exact width u (symbol i))
    (hv : Exact width v (symbol (i+1))) :
    Exact width (advance u v) (symbol (i+2)) := by
  apply ((((input_ok.times hv).scale 2).plus
    (((scale_ok.times scale_ok).times hu).scale (-1)))).congr
  intro x
  simp only [symbol,chebEval,pow_one,pow_succ]
  push_cast
  ring

end
end VortexM2.Aspen
