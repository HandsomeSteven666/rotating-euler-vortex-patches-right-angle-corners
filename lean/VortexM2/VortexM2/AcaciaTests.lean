import VortexM2.AcaciaFace

open Filter Set
namespace VortexM2.Acacia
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

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem a200 : aligned 0 (Aucuba.data 2 0 false) (Aucuba.data 2 1 false) = true :=
  by decide +kernel
theorem a201 : aligned 0 (Aucuba.data 2 0 true) (Aucuba.data 2 1 true) = true :=
  by decide +kernel
theorem a210 : aligned 1 (Aucuba.data 2 1 false) (Aucuba.data 2 2 false) = true :=
  by decide +kernel
theorem a211 : aligned 1 (Aucuba.data 2 1 true) (Aucuba.data 2 2 true) = true :=
  by decide +kernel
theorem a220 : aligned 2 (Aucuba.data 2 2 false) (Aucuba.data 2 3 false) = true :=
  by decide +kernel
theorem a221 : aligned 2 (Aucuba.data 2 2 true) (Aucuba.data 2 3 true) = true :=
  by decide +kernel
theorem a240 : aligned 4 (Aucuba.data 2 4 false) (Aucuba.data 2 5 false) = true :=
  by decide +kernel
theorem a241 : aligned 4 (Aucuba.data 2 4 true) (Aucuba.data 2 5 true) = true :=
  by decide +kernel
theorem a250 : aligned 5 (Aucuba.data 2 5 false) (Aucuba.data 2 6 false) = true :=
  by decide +kernel
theorem a251 : aligned 5 (Aucuba.data 2 5 true) (Aucuba.data 2 6 true) = true :=
  by decide +kernel
theorem a260 : aligned 6 (Aucuba.data 2 6 false) (Aucuba.data 2 7 false) = true :=
  by decide +kernel
theorem a261 : aligned 6 (Aucuba.data 2 6 true) (Aucuba.data 2 7 true) = true :=
  by decide +kernel
theorem a300 : aligned 0 (Aucuba.data 3 0 false) (Aucuba.data 3 1 false) = true :=
  by decide +kernel
theorem a301 : aligned 0 (Aucuba.data 3 0 true) (Aucuba.data 3 1 true) = true :=
  by decide +kernel
theorem a310 : aligned 1 (Aucuba.data 3 1 false) (Aucuba.data 3 2 false) = true :=
  by decide +kernel
theorem a311 : aligned 1 (Aucuba.data 3 1 true) (Aucuba.data 3 2 true) = true :=
  by decide +kernel
theorem a320 : aligned 2 (Aucuba.data 3 2 false) (Aucuba.data 3 3 false) = true :=
  by decide +kernel
theorem a321 : aligned 2 (Aucuba.data 3 2 true) (Aucuba.data 3 3 true) = true :=
  by decide +kernel
theorem a340 : aligned 4 (Aucuba.data 3 4 false) (Aucuba.data 3 5 false) = true :=
  by decide +kernel
theorem a341 : aligned 4 (Aucuba.data 3 4 true) (Aucuba.data 3 5 true) = true :=
  by decide +kernel
theorem a350 : aligned 5 (Aucuba.data 3 5 false) (Aucuba.data 3 6 false) = true :=
  by decide +kernel
theorem a351 : aligned 5 (Aucuba.data 3 5 true) (Aucuba.data 3 6 true) = true :=
  by decide +kernel
theorem a360 : aligned 6 (Aucuba.data 3 6 false) (Aucuba.data 3 7 false) = true :=
  by decide +kernel
theorem a361 : aligned 6 (Aucuba.data 3 6 true) (Aucuba.data 3 7 true) = true :=
  by decide +kernel

theorem aligned_all (hm : m ∈ Icc 2 3) (hj : j < 7) (hn : j ≠ 3) (p : Bool) :
    aligned j (Aucuba.data m j p) (Aucuba.data m (j+1) p) = true := by
  have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> cases p
  · exact a200
  · exact a201
  · exact a210
  · exact a211
  · exact a220
  · exact a221
  · exact a240
  · exact a241
  · exact a250
  · exact a251
  · exact a260
  · exact a261
  · exact a300
  · exact a301
  · exact a310
  · exact a311
  · exact a320
  · exact a321
  · exact a340
  · exact a341
  · exact a350
  · exact a351
  · exact a360
  exact a361

end
end VortexM2.Acacia
