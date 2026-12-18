import VortexM2.SepalData

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def word (i : ℕ) := table.getD i 0
def value (i : ℕ) := evaluated (word i) i
def deriv (i : ℕ) := slope (word i) i
def factor := (Stem.piCode:ℝ)/2^120
def seed : Block :=
  ⟨0,2*Stem.piCode,((2*Stem.piCode).natAbs:ℤ)⟩

def mult (i : ℕ) (a : ℤ) := Block.plus field (seed.scale a) ((code (coeff i)).scale (-1))

def defect (i : ℕ) :=
  let c := code (word i)
  Block.plus field (((mult i 2).times (rate (word i) i)).scale (2^117))
    (((mult i 1).times (c.times c)).scale 2)

def prior (i : ℕ) := if i = 0 then unit else finish (word (i-1))
def check (i : ℕ) :=
  let p := lift (word i)
  decide (Density.mass p.tail ≤ p.headD 0) &&
  decide (Density.mass p ≤ 2*unit) &&
  decide ((first (word i)-prior i).natAbs ≤ 16) &&
  Block.test field 385 (2^256) (defect i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 2048 in
theorem all : (List.range 10).all check = true := by decide +kernel

theorem verified (hi : i < 10) : check i = true :=
  List.all_eq_true.mp all _ (List.mem_range.mpr hi)

theorem seed_ok : Exact field seed (fun _ => 2^121*factor) := by
  refine ⟨[2*Stem.piCode],?_,?_,fun x z _ => ?_⟩
  · rw [Mask.pack,Mask.pack,mul_zero,add_zero];rfl
  · simp [Density.mass,seed]
  · simp only [Disk.value,Int.cast_mul,Int.cast_ofNat,mul_zero,add_zero,
      seed,pow_zero,one_mul,factor]
    push_cast
    ring

theorem mult_ok (i : ℕ) (a : ℤ) :
    Exact field (mult i a)
      (fun x => 2^121*(a*factor-poly (coeff i) x)) := by
  apply ((seed_ok.scale a).plus ((Stem.code_ok _).scale (-1))).congr
  intro x
  push_cast
  ring

theorem residual (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |(2*factor-frequency i t)*deriv i t + 2*(factor-frequency i t)*(value i t)^2| ≤ 1/2^98 := by
  have h := verified hi
  simp only [check,Bool.and_eq_true] at h
  have he := (((mult_ok i 2).times (Stem.rate_ok (word i) hi)).scale (2^117)).plus
    (((mult_ok i 1).times ((Stem.code_ok (word i)).times (Stem.code_ok (word i)))).scale 2)
  have hv := he.bound h.2 (Frond.position_mem ht)
  rw [Frond.time_eq,abs_le] at hv
  push_cast at hv
  unfold frequency value deriv evaluated
  rw [abs_le]
  constructor <;> linarith only [hv.1,hv.2]

end
end VortexM2.Sepal
