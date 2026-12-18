import VortexM2.CloverNormalize

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def floor : ℝ := 1/2^80
def ceiling (d : ℝ) := top d/d

def ray (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  ∑ k ∈ Finset.range m, combined (d/m) (mfoldPolarPoint m d (F d))
    (polarUnit (Orbit.angle m k (d*x))) (rad m (F (d*x)))

def strip (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := ∫ x in floor..ceiling d, ray m F d x

theorem floor_pos : 0 < floor := by norm_num [floor]
theorem floor_le : floor ≤ 1 := by norm_num [floor]
theorem ceiling_le (hd : 0 < d) : ceiling d ≤ 96 :=
  (div_le_iff₀ hd).mpr (min_le_left _ _)

theorem height (hd : d ∈ Ioc 0 Real.pi) : 1 ≤ ceiling d := by
  rw [ceiling,le_div_iff₀ hd.1,one_mul]
  exact (trim hd).right.trans (trim hd).inside

theorem within (hd : d ∈ Ioc 0 Real.pi) (hx : x ∈ Icc floor (ceiling d)) :
    d*x ∈ Ioc 0 Real.pi := by
  have hu := (le_div_iff₀ hd.1).mp hx.2
  rw [mul_comm] at hu
  exact ⟨mul_pos hd.1 (floor_pos.trans_le hx.1),hu.trans (trim hd).phase⟩

theorem scaled (hm : 2 ≤ m) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d)) (F : ℝ → ℝ) :
    d*shortDensity m F d (d*x) = ray m F d x := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hm'
  have hv := within hd hx
  rw [shortDensity,← mul_assoc,Finset.mul_sum,ray]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [near_eq he (boundary hm hv k F),← mul_assoc,show d*((m:ℝ)/d^2)*(d/m) = 1 by
    have := hd.1; field_simp;ring,one_mul]

theorem endpoints (hd : d ∈ Ioc 0 Real.pi) :
    d*floor = pad d ∧ d*ceiling d = top d :=
  ⟨by rw [floor,pad];ring,mul_div_cancel₀ _ hd.1.ne'⟩

theorem integral_eq (hm : 2 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    strip m F d = ∫ s in pad d..top d, shortDensity m F d s := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a:=floor) (b:=ceiling d) (shortDensity m F d) d
  rw [(endpoints hd).1,(endpoints hd).2,smul_eq_mul,← intervalIntegral.integral_const_mul] at he
  rw [strip,← he]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (floor_le.trans (height hd))] at hx
  exact (scaled hm hd hx F).symm

theorem strip_error (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) :
    |short m F d-strip m F d| ≤ 1/10^18 := by
  have hf := trim hd
  have hl := hf.apart.le.trans (hf.left.le.trans (hf.right.trans hf.inside))
  have hi := short_i hm.1 hg hd le_rfl hf.first.le hl
  have hj := short_i hm.1 hg hd hf.first.le hl le_rfl
  rw [BoundaryLog.short_interval hd,integral_eq hm.1 hd,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,add_sub_cancel_right]
  exact (origin hm hg hd).trans (by norm_num)

end
end VortexM2.Clover
