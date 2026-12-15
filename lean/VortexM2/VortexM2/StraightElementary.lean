import VortexM2.StraightData

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
set_option exponentiation.threshold 1024
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

open Polar (angBase logBase)

def logSmall (a b : ℕ) :=
  Nat.div (Nat.mul (plus (Nat.mul a a) (Nat.mul b b)) (Nat.mul 2 a)) b

def angSmall (a b : ℕ) :=
  Nat.div (Nat.mul (minus (Nat.mul a a) (Nat.mul b b)) a) b

def logUnit (a b : ℕ) :=
  let u := Nat.mul 256 a
  let i := Nat.div u b
  let v := Nat.mul i b
  Nat.add (logBase i) (logSmall (Nat.sub u v) (Nat.add (Nat.add (Nat.mul 512 b) u) v))

def angUnit (a b : ℕ) :=
  let u := Nat.mul 256 a
  let i := Nat.div u b
  Nat.add (angBase i) (angSmall (Nat.sub u (Nat.mul i b))
    (Nat.add (Nat.mul 256 b) (Nat.mul i a)))

def atan (a b : ℕ) :=
  if a ≤ b then angUnit a b else Nat.sub (Nat.mul 2 (angBase 256)) (angUnit b a)

def logNat (n : ℕ) :=
  let l := Polar.locate n 12 0
  let t := Nat.pow 2 l
  Nat.add (Nat.mul l LogFit.logTwo) (logUnit (Nat.sub n t) t)

theorem logSmall_eq (a b : ℕ) : logSmall a b = Polar.logStep a b := by
  rw [logSmall, plus_eq]
  rfl

theorem angSmall_eq (a b : ℕ) : angSmall a b = Polar.angle a b := by
  rw [angSmall, minus_eq]
  rfl

theorem logUnit_eq (a b : ℕ) : logUnit a b = Polar.logUnit a b := by
  simp only [logUnit,logSmall_eq]
  rfl

theorem angUnit_eq (a b : ℕ) : angUnit a b = Polar.angUnit a b := by
  simp only [angUnit,angSmall_eq]
  rfl

theorem atan_eq (a b : ℕ) : atan a b = Polar.atan a b := by
  simp only [atan,angUnit_eq]
  rfl

theorem logNat_eq (n : ℕ) : logNat n = Polar.logNat n := by
  simp only [logNat,logUnit_eq]
  rfl

end
end VortexM2.Straight
