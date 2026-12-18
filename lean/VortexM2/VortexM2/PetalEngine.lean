import VortexM2.PetalPair

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def val (m i : ℕ) : Pair := ⟨code (re m i),code (im m i)⟩
def der (m i : ℕ) : Pair := ⟨rate (re m i) i,rate (im m i) i⟩
def rhs (m i : ℕ) : Pair :=
  let w := Bud.word m i
  ⟨Block.plus field ((Stem.code w).scale 16) ((Stem.rate w i).scale (-1)),scalar (2^125)⟩
def prod (m i : ℕ) := (rhs m i).times (val m i)
def lhs (m i : ℕ) := sub (sub (der m i) (mul (val m i) 16)) (rhs m i)
def diff (m i : ℕ) :=
  sub (mul (lhs m i) (m*2^242)) (realMul (Stem.code (coeff i)) (prod m i))

def join (m i : ℕ) :=
  decide (i = 0) || (decide (first (re m i) = finish (re m (i-1))) &&
    decide (first (im m i) = finish (im m (i-1))))

def check (m i : ℕ) :=
  join m i &&
  decide ((prod m i).re.cost+(prod m i).im.cost ≤ 16*2^246) &&
  bounded (diff m i) 409 (2^260)

def stop (m : ℕ) :=
  decide ((finish (re m 9)+Stem.finish (Bud.word m 9)).natAbs ≤ 32) &&
  decide ((finish (im m 9)+unit).natAbs ≤ 32)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem v20 : check 2 0 = true := by decide +kernel
theorem v21 : check 2 1 = true := by decide +kernel
theorem v22 : check 2 2 = true := by decide +kernel
theorem v23 : check 2 3 = true := by decide +kernel
theorem v24 : check 2 4 = true := by decide +kernel
theorem v25 : check 2 5 = true := by decide +kernel
theorem v26 : check 2 6 = true := by decide +kernel
theorem v27 : check 2 7 = true := by decide +kernel
theorem v28 : check 2 8 = true := by decide +kernel
theorem v29 : check 2 9 = true := by decide +kernel

theorem v30 : check 3 0 = true := by decide +kernel
theorem v31 : check 3 1 = true := by decide +kernel
theorem v32 : check 3 2 = true := by decide +kernel
theorem v33 : check 3 3 = true := by decide +kernel
theorem v34 : check 3 4 = true := by decide +kernel
theorem v35 : check 3 5 = true := by decide +kernel
theorem v36 : check 3 6 = true := by decide +kernel
theorem v37 : check 3 7 = true := by decide +kernel
theorem v38 : check 3 8 = true := by decide +kernel
theorem v39 : check 3 9 = true := by decide +kernel

theorem verified (hm : m ∈ Icc 2 3) (hi : i < 10) : check m i = true := by
  have hh : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases hh with rfl|rfl <;> interval_cases i
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v27
  · exact v28
  · exact v29
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v37
  · exact v38
  · exact v39

theorem terminal : [2,3].all stop = true := by decide +kernel

end
end VortexM2.Petal
