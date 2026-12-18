import VortexM2.SepalCoordinate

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

open Density (mass)
open Bridge (Frame)
open Frond (data)

def lower (w : ℕ) :=
  let p := lift w
  decide (mass p.tail + 2^34 ≤ p.headD 0)

def small (w : ℕ) := decide (mass (lift w) ≤ 2^85)
def poleCheck (m i j : ℕ) :=
  small ((data m i).getD (4*j+2) 0) && small ((data m i).getD (4*j+3) 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem lower_all : (List.range 10).all (fun i => lower (word i)) = true := by
  decide +kernel

theorem poles_all : [2,3].all (fun m => (List.range 10).all
    (fun i => (List.range m).all (poleCheck m i))) = true := by
  decide +kernel

def zeta (i : ℕ) (t : ℝ) := value i t - 1/2^86

theorem nonneg {p₀ : Poly} (hh : mass p₀.tail + 2^34 ≤ p₀.headD 0)
    (hx : x ∈ Icc (-1:ℝ) 1) : 2^34 ≤ (terms 0 p₀).eval x := by
  cases p₀ with
  | nil => norm_num [mass] at hh
  | cons a p =>
    have he : (mass p:ℝ)+2^34 ≤ a := by exact_mod_cast (show mass p + 2^34 ≤ a from hh)
    have ht := (abs_le.mp (bound p 1 hx)).1
    simp only [terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_zero,
      Polynomial.Chebyshev.T_zero,Polynomial.eval_one,mul_one]
    linarith only [he,ht]

theorem zeta_mem (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    zeta i t ∈ Icc (0:ℝ) 1 := by
  have hh : lower (word i) = true := List.all_eq_true.mp lower_all i (List.mem_range.mpr hi)
  simp only [lower,decide_eq_true_eq] at hh
  have hp := nonneg hh (Frond.position_mem ht)
  have he := Mask.near (time_domain hi ht)
  have hu := Bridge.zmem ⟨he.pos,he.le.trans he.domain.2⟩
  constructor
  · unfold zeta value evaluated poly
    linarith only [hp]
  · unfold zeta
    linarith only [(abs_le.mp (coordinate hi ht)).2,hu.2]

theorem zeta_close (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |zeta i t-centerZ (Mask.angle t)| ≤ 1/2^85 := by
  unfold zeta
  have hh := abs_le.mp (coordinate hi ht)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2]

theorem q_close (ha : Atlas.test A = true) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mellinQ (Hol.source A) (zeta i t)-mellinQ (Hol.source A) (centerZ (Mask.angle t))| ≤
      1/2^83 := by
  have he := Mask.near (time_domain hi ht)
  have hu := Bridge.zmem ⟨he.pos,he.le.trans he.domain.2⟩
  have hh : ‖(zeta i t:ℂ)-centerZ (Mask.angle t)‖ ≤ 1/2^85 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact zeta_close hi ht
  have hq := (Atlas.control ha _ hu _ (hh.trans (by norm_num))).2
  rw [Disk.q_real,Disk.q_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hq
  exact hq.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by norm_num))

end
end VortexM2.Sepal
