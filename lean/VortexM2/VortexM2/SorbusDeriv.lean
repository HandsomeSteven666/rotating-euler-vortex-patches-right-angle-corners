import VortexM2.SorbusMix

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

theorem lift_deriv (v : Cassis.Vector) (t : ℝ) :
    HasDerivAt (fun s => liftP v (Salix.loc s)) (rateP v (Salix.loc t)) t := by
  have he := (Prunus.derive v.r t).ofReal_comp.add
    ((Prunus.derive v.i t).ofReal_comp.mul_const Complex.I)
  convert he using 1
  · funext x
    apply Complex.ext <;> simp [liftP]
  · apply Complex.ext <;> simp [rateP]

theorem mix_deriv {b : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ n, HasDerivAt (fun u => b u n) (c n) x) (e : ℝ) (U : ℂ) :
    HasDerivAt (fun u => mix e U (b u)) (mix e U c) x := by
  have h₁ := ((hb 1).sub ((hb 0).div_const 2)).const_mul ((e:ℂ)*moment 2 U)
  have h₂ := ((((hb 1).const_mul 2).add (hb 2)).div_const 3).const_mul ((e:ℂ)^2*moment 3 U)
  have h₃ := (((hb 2).div_const 4).add ((hb 3).div_const 6)).const_mul ((e:ℂ)^3*moment 4 U)
  have h₄ := ((((hb 3).const_mul 2).div_const 15).add ((hb 4).div_const 10)).const_mul
    ((e:ℂ)^4*moment 5 U)
  have h₅ := (((hb 4).div_const 12).add ((hb 5).div_const 15)).const_mul ((e:ℂ)^5*moment 6 U)
  exact (((h₁.sub h₂).add h₃).sub h₄).add h₅

def time (d x : ℝ) := Sap.time d-Real.log x
def primitive (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  responseAt m F d (fun n => (x:ℂ)*liftP (tableAt m n) (Salix.loc (time d x)))
def linear (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  responseAt m F d (fun n => (x:ℂ)*liftP (tableAt m n) 1)

theorem deriv (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (hx : 0 < x) :
    HasDerivAt (primitive m F d) (responseAt m F d (valueB m false (Salix.loc (time d x)))) x := by
  have ht : HasDerivAt (time d) (-x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_sub (Sap.time d)
  have h (n : ℕ) := ((hasDerivAt_id' x).ofReal_comp).mul
    ((lift_deriv (tableAt m n) (time d x)).scomp x ht)
  have hv (n : ℕ) : HasDerivAt
      (fun u : ℝ => (u:ℂ)*liftP (tableAt m n) (Salix.loc (time d u)))
      (valueB m false (Salix.loc (time d x)) n) x := by
    convert h n using 1
    simp only [valueB,Bool.false_eq_true,if_false,Prunus.slope,Complex.real_smul,Function.comp_apply]
    push_cast
    have hh : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (mix_deriv (b:=fun u n => (u:ℂ)*liftP (tableAt m n) (Salix.loc (time d u)))
      hv (d/m) (Maple.vector m F d))

theorem linear_deriv (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :
    HasDerivAt (linear m F d) (responseAt m F d (fun n => liftP (tableAt m n) 1)) x := by
  have hv (n : ℕ) : HasDerivAt (fun u : ℝ => (u:ℂ)*liftP (tableAt m n) 1)
      (liftP (tableAt m n) 1) x := by
    simpa only [Complex.ofReal_one,one_mul] using
      ((hasDerivAt_id' x).ofReal_comp.mul_const (liftP (tableAt m n) 1))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (mix_deriv (b:=fun u n => (u:ℂ)*liftP (tableAt m n) 1)
      hv (d/m) (Maple.vector m F d))

end
end VortexM2.Sorbus
