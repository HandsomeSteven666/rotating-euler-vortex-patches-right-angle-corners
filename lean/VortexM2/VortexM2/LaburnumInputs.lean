import VortexM2.LaburnumCodes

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

def valueA (m i : ℕ) (x : ℝ) : ℂ :=
  let v := entry m i 0
  ⟨Petal.poly v.r x,Petal.poly v.i x⟩

theorem axis_ok (m i : ℕ) : Represents (axis m i) (2^121) (valueA m i) :=
  ⟨Petal.code_ok _,Petal.code_ok _⟩

def delta (m i : ℕ) (x : ℝ) :=
  (Stem.frequency i (time i x):ℂ)*Petal.vector m i (time i x)-(m:ℂ)*(valueA m i x-1)

theorem difference_ok (m i : ℕ) : Represents (difference m i) (2^242) (delta m i) := by
  have hs : Exact field (Stem.code (Stem.coeff i))
      (fun x => 2^121*Stem.frequency i (time i x)) := by
    apply (Stem.code_ok _).congr
    intro x
    simp [Stem.frequency,Stem.evaluated,Stem.inverse]
  have ht := Petal.realMul_ok hs (Petal.val_ok m i)
  have hb := Prunus.raise_ok (Ilex.int_ok (sub_ok (axis_ok m i) Prunus.unit_ok) m) 121
  rw [show (2:ℝ)^242 = 2^121*2^121 by norm_num]
  unfold difference delta
  rw [show mul (sub (axis m i) unit) (m*2^121) =
    mul (mul (sub (axis m i) unit) m) (2^121) by
      simp [mul,Block.scale,abs_mul,mul_assoc,mul_comm,mul_left_comm]]
  simpa only [Int.cast_natCast] using sub_ok ht hb

set_option exponentiation.threshold 2048
theorem delta_bound (h : bounded (difference m i) 281 (2^150) = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : ‖delta m i x‖ ≤ 1/2^82 := by
  have hh := Petal.packed (difference_ok m i) (by positivity) h hx
  push_cast at hh
  linarith only [hh]

end
end VortexM2.Laburnum
