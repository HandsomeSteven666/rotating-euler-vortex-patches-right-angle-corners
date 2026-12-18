import VortexM2.LaburnumClose
import VortexM2.LaburnumLift
import VortexM2.LaburnumPassed

open Filter Set
namespace VortexM2.Laburnum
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

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}
set_option exponentiation.threshold 2048
theorem small_ok (h : Represents q (2^226) f) (hc : small q = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : ‖f x‖ ≤ 1/2^74 := by
  have hh := Petal.packed h (by positivity) hc hx
  push_cast at hh
  linarith only [hh]

theorem large_ok (h : Represents q (2^347) f) (hc : large q = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : ‖f x‖ ≤ 1/2^74 := by
  have hh := Petal.packed h (by positivity) hc hx
  push_cast at hh
  linarith only [hh]


theorem residual (hm : m ∈ Icc 2 3) (hi : i < 9) (hx : x ∈ Icc (-1:ℝ) 1) :
    Cotinus.Residual m (valueA m i x) (valueB m i x) := by
  have hh := passed hm hi
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hh
  have hv := Prunus.start_ok (B₁:=valueB m i) m (axis_ok m i) (b_ok m hi)
  have ht := small_ok hv hh.1.2 hx
  refine ⟨ht,?_,?_⟩
  · intro h n hn
    have hw := hh.2 n hn
    rw [step,if_pos h] at hw
    have hz := small_ok (Prunus.two_ok (B₁:=valueB m i) (axis_ok m i) (b_ok m hi) n) hw hx
    exact hz
  intro h n hn
  have hw := hh.2 n hn
  rw [step,if_neg (show m ≠ 2 by omega)] at hw
  have hz := large_ok (Prunus.three_ok (B₁:=valueB m i) (axis_ok m i) (b_ok m hi) n) hw hx
  exact hz

theorem valid (hp : Profile m F M) (hd : Cotinus.window d) (hx : x ∈ Icc start 96)
    (hi : i < 9) (ht : Sap.time (d*x) ∈ Icc (knot i) (knot (i+1))) :
    |ray m F d x-main m F d x-Cotinus.responseAt m F d
      (valueB m i (position i (Sap.time (d*x))))| ≤ 6/10^18 := by
  have hh := passed hp.order hi
  simp only [check,Bool.and_eq_true] at hh
  exact Cotinus.accuracy hp hd hx (close hp (hd.inner hx) hi ht hh.1.1)
    (residual hp.order hi (Frond.position_mem ht))

end
end VortexM2.Laburnum
