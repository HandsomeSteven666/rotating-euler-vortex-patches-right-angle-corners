import VortexM2.GinkgoSplit

open Filter Set
namespace VortexM2.Ginkgo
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

open Laurel (State Region Parameters leading trailing remainder state)
open Willow (Close same)
variable {X₀ Y₀ O O₀ T₀ S D J H K N P : ℂ}
variable {q w : State} {r : Region}
def nPart (v : State) (D : ℂ) := v.g*D
def mPart (v : State) (D J : ℂ) := v.v*J+2*I*v.u*D
def smooth (v : State) (X Y O T N P : ℂ) :=
  2+v.u-O*T+(3*(X*v.v)+Y*T)*N-(X*v.v+Y*T)*P
def tail (v : State) (X Y T N H K : ℂ) :=
  2+v.u+(X*v.v+Y*T)*N-(H+K+2*I*v.e*H)

structure Split (r : Region) (v : State) (X Y O T D J H K N P : ℂ) : Prop where
  d : ‖D‖ ≤ r.size
  j : ‖J‖ ≤ r.rate
  h : ‖H‖ ≤ 6
  k : ‖K‖ ≤ 14
  n : ‖nPart v D-N‖ ≤ 1/2^74
  m : ‖mPart v D J-P‖ ≤ 1/2^74
  f : ‖smooth v X Y O T N P‖ ≤ r.tol
  g : ‖tail v X Y T N H K‖ ≤ 1/2^62

theorem first_eq (E V S X Y O T D J : ℂ) :
    let a := state E V S
    leading a X Y O T D J = smooth a X Y O T (nPart a D) (mPart a D J) := by
  simp only [state,leading,smooth,nPart,mPart]
  ring

theorem second_eq (E V S X Y T D H K : ℂ) :
    let a := state E V S
    trailing a X Y T D H K = tail a X Y T (nPart a D) H K := by
  simp only [state,trailing,tail,nPart]
  ring

theorem append {α ε : ℝ} (hu : Close Z W α ε) (he : ‖W-X‖ ≤ 1/2^74) :
    Close Z X (α+1) (ε+1/2^74) := by
  rw [norm_sub_rev] at he
  exact ⟨hu.exact.trans (by linarith only),
    (Willow.norm_le_norm_sub_add _ _).trans ((add_le_add he hu.approx).trans (by linarith only)),
    (norm_sub_le_norm_sub_add_norm_sub _ W _).trans (add_le_add hu.gap (by rwa [norm_sub_rev]))⟩

theorem front {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*leading (state E V S) X Y O T D J‖ ≤ 1/2^59 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h₃ := same (show ‖(3:ℂ)‖ ≤ 3 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have a := hp.x.mul hp.field.v
  have b := hp.y.mul hp.t
  have n := append (hp.field.g.mul (same hc.d)) hc.n
  have g := append ((hp.field.v.mul (same hc.j)).add
    ((hi.mul hp.field.u).mul (same hc.d))) hc.m
  have h := ((h₂.add hp.field.u).sub (hp.angle.mul hp.t)).add (((h₃.mul a).add b).mul n)
  have hh := (same hz).mul (h.sub ((a.add b).mul g))
  rw [first_eq]
  have he := mul_le_mul hz hc.f (norm_nonneg _) ((norm_nonneg _).trans hz)
  rw [← norm_mul] at he
  exact hh.pass he (by cases r <;> norm_num [Region.step,Region.factor,Region.size,
    Region.rate,Region.tol])

end
end VortexM2.Ginkgo
