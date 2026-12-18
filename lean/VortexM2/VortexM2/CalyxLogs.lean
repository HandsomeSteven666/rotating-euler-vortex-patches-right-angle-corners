import VortexM2.CalyxLipschitz

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def l2 : ℕ := 899756482030919243385101862961404
def l96 : ℕ := 5924862693954392007038936227726910

def valid (n a : ℕ) :=
  a*2^274+2^172 ≤ Polar.logNat n ∧ Polar.logNat n+2^172 ≤ (a+1)*2^274

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem passes : valid 2 l2 ∧ valid 96 l96 := by
  unfold valid
  decide +kernel

theorem logarithm {a : ℕ} (hn : 0 < n) (hu : n ≤ 96) (hc : valid n a) :
    Real.log n ∈ Icc ((a:ℝ)/2^110) ((a+1:ℝ)/2^110) := by
  have hh := Polar.log_error hn (hu.trans_lt (by decide))
  rw [Fine.scale,Nat.cast_pow,Nat.cast_ofNat,abs_le] at hh
  have h₁ : (a:ℝ)*2^274+2^172 ≤ (Polar.logNat n:ℝ) := by exact_mod_cast hc.1
  have h₂ : (Polar.logNat n:ℝ)+2^172 ≤ (a+1:ℝ)*2^274 := by exact_mod_cast hc.2
  constructor <;> linarith only [hh.1,hh.2,h₁,h₂]

theorem log2 : Real.log 2 ∈ Icc ((l2:ℝ)/2^110) ((l2+1:ℝ)/2^110) := by
  simpa only [Nat.cast_ofNat] using logarithm (by decide) (by decide) passes.1

theorem log96 : Real.log 96 ∈ Icc ((l96:ℝ)/2^110) ((l96+1:ℝ)/2^110) := by
  simpa only [Nat.cast_ofNat] using logarithm (by decide) (by decide) passes.2

end
end VortexM2.Calyx
