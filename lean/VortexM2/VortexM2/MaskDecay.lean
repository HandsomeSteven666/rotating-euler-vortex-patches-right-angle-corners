import VortexM2.MaskAudit

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly val degreeMul add mul)
open Density (mass mass_add mass_mul)
open Sap (ends)

/-- Generate all coefficients by a signed integer recurrence. The value
at -1 fixes the normalization without computing a transcendental constant. -/
def series : ℕ → ℕ → ℤ → Poly
  | 0, _, _ => []
  | n+1, i, v => v::series n (i+1) ((-64*v).tdiv (i+1))

def profile : Poly := series 320 0 (2^260)
def normal : ℤ := (ends profile).1
def gradient (p : Poly) := degreeMul 1 p.tail
def difference (p : Poly) := add (gradient p) (mul 64 p)

def verify (p : Poly) : Bool :=
  decide (2*(mass (gradient p)+64*mass p) < radix 384) &&
    accept 384 320 512 (pack 384 (gradient p)+64*pack 384 p) &&
    decide (2^352 ≤ (ends p).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verified : verify profile = true := by decide +kernel

theorem normal_bound : 2^352 ≤ normal := by
  have he := verified
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

theorem difference_bound (hx : |x| ≤ 1) : |val (difference profile) x| ≤ 163840 := by
  have he := verified
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at he
  have hc : 2*mass (difference profile) < radix 384 := by
    have hp := mass_add (gradient profile) (mul 64 profile)
    rw [mass_mul,abs_of_pos (show (0:ℤ) < 64 by decide)] at hp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (by decide)) he.1.1
  have hh : accept 384 320 512 (pack 384 (difference profile)) = true := by
    rw [difference,pack_add,pack_mul]
    exact he.1.2
  exact (value hc hh hx).trans (by norm_num)

theorem gradient_deriv (p : Poly) (x : ℝ) :
    HasDerivAt (val p) (val (gradient p) x) x := by
  cases p with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons a p =>
    obtain ⟨v,hv,he⟩ := Wall.diff_val p x
    change HasDerivAt (fun z => (a:ℝ)+z*val p z) (val (degreeMul 1 p) x) x
    rw [he 1,Nat.cast_one]
    exact ((hasDerivAt_id' x).mul hv).const_add _

theorem init (p : Poly) : val p (-1) = (ends p).1 := by
  induction p with
  | nil => simp [ends,val]
  | cons a p ih =>
    simp only [val,ends,ih,Int.cast_sub]
    ring

end
end VortexM2.Mask
