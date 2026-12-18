import VortexM2.PetalRoot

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

open Frond (read data pole)

def core (m i j : ℕ) := sub ((val m i).times (read (data m i) j).pole)
    (mul (anchorCode m j) (2^85))
def away (m i j : ℕ) := sub (realMul (Stem.code (coeff i)) (core m i j))
    (mul ((sub (anchorCode m j) (anchorCode m 0)).times (read (data m i) j).pole)
      (m*2^121))

def slot (m i j : ℕ) :=
  if j = 0 then bounded (core m i j) 281 (2^123)
  else bounded (away m i j) 409 (2^245)

def batch (m i : ℕ) :=
  decide ((val m i).re.cost+(val m i).im.cost ≤ 4*2^121) &&
    (List.range m).all (slot m i)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem p20 : batch 2 0 = true := by decide +kernel
theorem p21 : batch 2 1 = true := by decide +kernel
theorem p22 : batch 2 2 = true := by decide +kernel
theorem p23 : batch 2 3 = true := by decide +kernel
theorem p24 : batch 2 4 = true := by decide +kernel
theorem p25 : batch 2 5 = true := by decide +kernel
theorem p26 : batch 2 6 = true := by decide +kernel
theorem p27 : batch 2 7 = true := by decide +kernel
theorem p28 : batch 2 8 = true := by decide +kernel
theorem p29 : batch 2 9 = true := by decide +kernel

theorem p30 : batch 3 0 = true := by decide +kernel
theorem p31 : batch 3 1 = true := by decide +kernel
theorem p32 : batch 3 2 = true := by decide +kernel
theorem p33 : batch 3 3 = true := by decide +kernel
theorem p34 : batch 3 4 = true := by decide +kernel
theorem p35 : batch 3 5 = true := by decide +kernel
theorem p36 : batch 3 6 = true := by decide +kernel
theorem p37 : batch 3 7 = true := by decide +kernel
theorem p38 : batch 3 8 = true := by decide +kernel
theorem p39 : batch 3 9 = true := by decide +kernel

theorem tested (hm : m ∈ Icc 2 3) (hi : i < 10) : batch m i = true := by
  have hh : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases hh with rfl|rfl <;> interval_cases i
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p34
  · exact p35
  · exact p36
  · exact p37
  · exact p38
  · exact p39

theorem slot_test (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m) :
    slot m i j = true := by
  have hh := tested hm hi
  rw [batch,Bool.and_eq_true] at hh
  exact List.all_eq_true.mp hh.2 _ (List.mem_range.mpr hj)

theorem vector_bound (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖vector m i t‖ ≤ 4 := by
  have hh := tested hm hi
  rw [batch,Bool.and_eq_true,decide_eq_true_eq] at hh
  have he := max_norm (val_ok m i) (by positivity) (Frond.position_mem ht)
  rw [Frond.time_eq] at he
  have hc : (((val m i).re.cost+(val m i).im.cost:ℤ):ℝ) ≤ 4*2^121 := by exact_mod_cast hh.1
  linarith only [he,hc]

end
end VortexM2.Petal
