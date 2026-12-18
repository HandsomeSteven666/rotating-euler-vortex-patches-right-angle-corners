import VortexM2.AsterSites

open Filter Set
namespace VortexM2.Aster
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

open Acacia (Book slice close)
open Sage (a₀ b₀)
open Laurel (band)

def check (m : ℕ) (p : Bool) (v : Book) :=
  let l := Ligustrum.data m 3 p
  let r := Ligustrum.data m 4 p
  let u := Ligustrum.data m 6 p
  (slice a₀ l.d v.left.d && slice a₀ l.h v.left.h) &&
  (slice b₀ r.d v.right.d && slice b₀ r.h v.right.h) &&
  (slice Sage.scale u.d v.top.d && slice Sage.scale u.h v.top.h)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c203 :
    (slice a₀ (Ligustrum.data 2 3 false).d data20.left.d &&
     slice a₀ (Ligustrum.data 2 3 false).h data20.left.h) = true := by decide +kernel
theorem c204 :
    (slice b₀ (Ligustrum.data 2 4 false).d data20.right.d &&
     slice b₀ (Ligustrum.data 2 4 false).h data20.right.h) = true := by decide +kernel
theorem c206 :
    (slice Sage.scale (Ligustrum.data 2 6 false).d data20.top.d &&
     slice Sage.scale (Ligustrum.data 2 6 false).h data20.top.h) = true := by decide +kernel
theorem c20 : check 2 false data20 = true := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨c203,c204⟩,c206⟩

theorem c213 :
    (slice a₀ (Ligustrum.data 2 3 true).d data21.left.d &&
     slice a₀ (Ligustrum.data 2 3 true).h data21.left.h) = true := by decide +kernel
theorem c214 :
    (slice b₀ (Ligustrum.data 2 4 true).d data21.right.d &&
     slice b₀ (Ligustrum.data 2 4 true).h data21.right.h) = true := by decide +kernel
theorem c216 :
    (slice Sage.scale (Ligustrum.data 2 6 true).d data21.top.d &&
     slice Sage.scale (Ligustrum.data 2 6 true).h data21.top.h) = true := by decide +kernel
theorem c21 : check 2 true data21 = true := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨c213,c214⟩,c216⟩

theorem c303 :
    (slice a₀ (Ligustrum.data 3 3 false).d data30.left.d &&
     slice a₀ (Ligustrum.data 3 3 false).h data30.left.h) = true := by decide +kernel
theorem c304 :
    (slice b₀ (Ligustrum.data 3 4 false).d data30.right.d &&
     slice b₀ (Ligustrum.data 3 4 false).h data30.right.h) = true := by decide +kernel
theorem c306 :
    (slice Sage.scale (Ligustrum.data 3 6 false).d data30.top.d &&
     slice Sage.scale (Ligustrum.data 3 6 false).h data30.top.h) = true := by decide +kernel
theorem c30 : check 3 false data30 = true := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨c303,c304⟩,c306⟩

theorem c313 :
    (slice a₀ (Ligustrum.data 3 3 true).d data31.left.d &&
     slice a₀ (Ligustrum.data 3 3 true).h data31.left.h) = true := by decide +kernel
theorem c314 :
    (slice b₀ (Ligustrum.data 3 4 true).d data31.right.d &&
     slice b₀ (Ligustrum.data 3 4 true).h data31.right.h) = true := by decide +kernel
theorem c316 :
    (slice Sage.scale (Ligustrum.data 3 6 true).d data31.top.d &&
     slice Sage.scale (Ligustrum.data 3 6 true).h data31.top.h) = true := by decide +kernel
theorem c31 : check 3 true data31 = true := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨c313,c314⟩,c316⟩


def data (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then data21 else data20) else (if p then data31 else data30)

theorem collapsed (hm : m ∈ Icc 2 3) (p : Bool) : check m p (data m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact c20
  · exact c21
  · exact c30
  exact c31

def Bound (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := data m p
  let z := Ligustrum.data m 3 p
  let l := Flax.coord (band 3) (Real.log (1/2))
  let w := Ligustrum.data m 4 p
  let r := Flax.coord (band 4) (Real.log (1/2))
  let k := Ligustrum.data m 6 p
  let u := (1:ℝ)
  ‖z.d.val l y-v.left.d.val y‖ ≤ 1/2^83 ∧ ‖z.h.val l y-v.left.h.val y‖ ≤ 1/2^83 ∧
  ‖w.d.val r y-v.right.d.val y‖ ≤ 1/2^83 ∧ ‖w.h.val r y-v.right.h.val y‖ ≤ 1/2^83 ∧
  ‖k.d.val u y-v.top.d.val y‖ ≤ 1/2^83 ∧ ‖k.h.val u y-v.top.h.val y‖ ≤ 1/2^83

theorem sliced (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bound m p y := by
  have hc := collapsed hm p
  simp only [check,Bool.and_eq_true] at hc
  exact ⟨close Sage.left hc.1.1.1 hy, close Sage.left hc.1.1.2 hy,
    close Spruce.right hc.1.2.1 hy, close Spruce.right hc.1.2.2 hy,
    close unity hc.2.1 hy, close unity hc.2.2 hy⟩

end
end VortexM2.Aster
