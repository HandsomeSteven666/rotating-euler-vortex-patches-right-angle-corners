import VortexM2.WisteriaSeed

open Filter Set
namespace VortexM2.Wisteria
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

open BoundaryLog (Small ratio series piece)
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}


theorem term_deriv {b : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ n, HasDerivAt (fun u => b u n) (c n) x) (e : ℝ) (T : ℂ) :
    HasDerivAt (fun u => term e T (b u)) (term e T c) x := by
  have h₁ := ((hb 1).sub (((hb 0).const_mul (e:ℂ)).div_const 2)).const_mul (T^2)
  unfold term
  refine h₁.add (HasDerivAt.sum (A:=fun j u => (-T)^(j+3)*factor e (j+1) (b u)) ?_)
  intro j _
  exact ((((((hb (j+1)).const_mul (e:ℂ)).div_const _).add ((hb (j+1+1)).div_const _)).const_mul
    2).div_const (↑(j+1+2:ℕ):ℂ)).const_mul _

theorem mix_deriv {b : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ n, HasDerivAt (fun u => b u n) (c n) x) (e : ℝ) (U : ℂ) :
    HasDerivAt (fun u => mix e U (b u)) (mix e U c) x :=
  (term_deriv hb e (-Maple.pick false U)).add (term_deriv hb e (-Maple.pick true U))

theorem by_parts (hx : 0 < x) {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v (time d x)) (n : ℕ) :
    HasDerivAt (fun u : ℝ => (u:ℂ)⁻¹^n*((u:ℂ)*f (time d u)))
      ((x:ℂ)⁻¹^n*((1-(n:ℂ))*f (time d x)-v)) x := by
  have ht : HasDerivAt (time d) (-x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_sub (Sap.time d)
  have hu : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ho := (hasDerivAt_id' x).ofReal_comp
  have hi : HasDerivAt (fun u : ℝ => (u:ℂ)⁻¹^n)
      ((n:ℂ)*(x:ℂ)⁻¹^(n-1)*(-((x:ℂ)^2)⁻¹)) x := by
    simpa using ((hasDerivAt_inv hx.ne').pow n).ofReal_comp
  have hv := hi.mul (ho.mul (hf.scomp x ht))
  convert hv using 1
  simp only [Complex.real_smul,Function.comp_apply]
  push_cast
  cases n with
  | zero => simp;field_simp;ring
  | succ n =>
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ (x:ℂ)⁻¹ n]
    generalize (x:ℂ)⁻¹^n = y
    field_simp
    ring

end
end VortexM2.Wisteria
