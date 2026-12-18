import VortexM2.GenistaValues
import VortexM2.GenistaPassed

open Filter Set
namespace VortexM2.Genista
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

open Frond (Pair Represents)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Wisteria (Band scaled mix orient moments)
open Laburnum (liftP rateP atX rate)
open Sorbus (time)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}


theorem task_ok (m n : ℕ) (hi : i < 7) :
    Represents (task m i n) (2^226) (fun x =>
      2*(Petal.vector m i (Frond.time i x)*rawB m i x (n+1))-rawB m i x n) := by
  have hh := Ilex.int_ok ((Petal.val_ok m i).times (code_ok m (n+1) hi)) 2
  have ht := Prunus.raise_ok (code_ok m n hi) 121
  rw [show (2:ℝ)^226 = 2^121*2^105 by norm_num]
  simpa only [Int.cast_ofNat] using sub_ok hh ht

set_option exponentiation.threshold 2048
theorem residual (hm : m ∈ Icc 2 3) (hi : i < 7)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    Wisteria.Residual (Petal.vector m i t) (valueB m i (position i t)) := by
  intro n hn
  have hh := Petal.packed (task_ok m n hi) (by positivity)
    (valid hm hi hn) (Frond.position_mem ht)
  rw [Frond.time_eq] at hh
  push_cast at hh
  have ha : ‖2*(Petal.vector m i t*rawB m i (position i t) (n+1))-
      rawB m i (position i t) n‖ ≤ 1/2^74 := by linarith only [hh]
  rw [valueB,valueB,show ∀ X U V : ℂ, X*(2^(n+1)*U)-2^n*V = 2^n*(2*(X*U)-V) by
    intros;ring,norm_mul,norm_pow,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (by ring)

def approx (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (i : ℕ) (x : ℝ) :=
  (mix (d/m) (Maple.vector m F d) (scaled x (valueB m i (position i (time d x))))).re

theorem accuracy (hp : Profile m F M) (h : Band d x) (hi : i < 7)
    (ht : Laburnum.range i d x) :
    |main m F d x-approx m F d i x| ≤ 13/10^18 := by
  have he : Sap.time (d*x) = time d x := Aspen.time_scale h.win.1 h.xpos
  have ha : Sap.time (d*x) ∈ Icc (knot i) (knot (i+1)) := he.symm ▸ ht
  exact Wisteria.certify hp h (by omega : i < 9) ha (by rw [he];exact zero _ _ _)
    (by rw [he];exact residual hp.order hi ht)

end
end VortexM2.Genista
