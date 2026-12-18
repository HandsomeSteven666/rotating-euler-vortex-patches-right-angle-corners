import VortexM2.StemRot2
import VortexM2.StemRot3
import VortexM2.StemDecay

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def realInit (m j : ℕ) : ℤ :=
  if m = 2 then -unit else if j = 1 then unit else -(2^119)

def imagInit (m j : ℕ) : ℤ :=
  if m = 2 ∨ j = 1 then 0 else if j = 0 then sineCode else -sineCode

def words (m : ℕ) := if m = 2 then rot2 else rot3
def re (m j i : ℕ) := (words m).getD (2*(m*i+j)) 0
def im (m j i : ℕ) := (words m).getD (2*(m*i+j)+1) 0

def target (v : ℤ) (f : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then v else finish (f (i-1))

def diff (w q : ℕ) := Block.plus field (code w) ((code q).scale (-(2^34)))

def defect (m i w v : ℕ) (a : ℤ) :=
  Block.plus field ((rate w i).scale (m*2^117)) (((code (coeff i)).times (code v)).scale a)

def valid (w q : ℕ) (u : ℤ) :=
  decide ((first w-u).natAbs ≤ 8) &&
    decide ((code w).cost ≤ 2^123) && Block.test field 129 (2^35) (diff w q)

def pass (m j i : ℕ) : Bool :=
  let w := re m j i
  let v := im m j i
  let row := Frond.data m i
  valid w (row.getD (4*j) 0) (target (realInit m j) (re m j) i) &&
    valid v (row.getD (4*j+1) 0) (target (imagInit m j) (im m j) i) &&
    Block.test field 257 (2^133) (defect m i w v (-2)) &&
    Block.test field 257 (2^133) (defect m i v w 2)

def check (m i : ℕ) := (List.range m).all (fun j => pass m j i)

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

theorem ok2_0 : check 2 0 = true := by decide +kernel
theorem ok2_1 : check 2 1 = true := by decide +kernel
theorem ok2_2 : check 2 2 = true := by decide +kernel
theorem ok2_3 : check 2 3 = true := by decide +kernel
theorem ok2_4 : check 2 4 = true := by decide +kernel
theorem ok2_5 : check 2 5 = true := by decide +kernel
theorem ok2_6 : check 2 6 = true := by decide +kernel
theorem ok2_7 : check 2 7 = true := by decide +kernel
theorem ok2_8 : check 2 8 = true := by decide +kernel
theorem ok2_9 : check 2 9 = true := by decide +kernel

theorem ok3_0 : check 3 0 = true := by decide +kernel
theorem ok3_1 : check 3 1 = true := by decide +kernel
theorem ok3_2 : check 3 2 = true := by decide +kernel
theorem ok3_3 : check 3 3 = true := by decide +kernel
theorem ok3_4 : check 3 4 = true := by decide +kernel
theorem ok3_5 : check 3 5 = true := by decide +kernel
theorem ok3_6 : check 3 6 = true := by decide +kernel
theorem ok3_7 : check 3 7 = true := by decide +kernel
theorem ok3_8 : check 3 8 = true := by decide +kernel
theorem ok3_9 : check 3 9 = true := by decide +kernel

theorem verified (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m) :
    pass m j i = true := by
  have he : check m i = true := by
    obtain ⟨h1,h2⟩ := hm
    interval_cases m <;> interval_cases i
    · exact ok2_0
    · exact ok2_1
    · exact ok2_2
    · exact ok2_3
    · exact ok2_4
    · exact ok2_5
    · exact ok2_6
    · exact ok2_7
    · exact ok2_8
    · exact ok2_9
    · exact ok3_0
    · exact ok3_1
    · exact ok3_2
    · exact ok3_3
    · exact ok3_4
    · exact ok3_5
    · exact ok3_6
    · exact ok3_7
    · exact ok3_8
    · exact ok3_9
  exact List.all_eq_true.mp he _ (List.mem_range.mpr hj)

end
end VortexM2.Stem
