import VortexM2.HazelIntegral

open Set hiding prod
namespace VortexM2.Larch
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Alder (Input outer inner project)
variable {side : Bool}
open Alder (slopeCode crossSection radius slope_ok diag_ok drift transport project_range)
variable {entry : Input}

def base (side : Bool) : ℝ := if side then 1 else -1
def center (side : Bool) : ℤ := if side then 9*2^106 else 13*2^106
def arg (side : Bool) (x y : ℝ) := (11-2*base side+50*y-x)/64

def test (side : Bool) (p : Input) (r : Poly) :=
  decide (p.rows.length ≤ 37) &&
    Cedar.test 144 25 1825 (2^16) (slopeCode p) &&
    Frond.Block.test 144 153 (2^15) (crossSection p) &&
    Calyx.check (center side) Alder.radius r 120 p.sample

theorem moved (hc : test side entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let z := project 1 50 x y
    |entry.atPoint x y-entry.atPoint (-z) z| ≤ 1/2^89 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |drift entry.data 1 50 u v| ≤ 2^25 := by
    have ht := (slope_ok hc.1.1.1).bound hc.1.1.2 hu hv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    push_cast at ht
    linarith only [ht]
  have ht := transport (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<50) hx hy hh
  dsimp only at ht ⊢
  rw [Input.atPoint,Input.atPoint,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^110)]
  exact (div_le_div_of_nonneg_right ht (by norm_num)).trans (by norm_num)

theorem line_checked (hc : test side entry p = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x (-x)-Calyx.image entry.sample x| ≤ 1/2^89 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := (diag_ok hc.1.1.1).bound hc.1.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^112)] at hh
  push_cast at hh
  linarith only [hh]

theorem sound (hc : test side entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x y-Calyx.value p 120 (arg side x y)| ≤ 1/2^81 := by
  let z := project 1 50 x y
  have hz : z ∈ Icc (-1:ℝ) 1 :=
    project_range (by norm_num) (by norm_num) hx hy
  have hu : -z ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hz.1,hz.2]
  have hh := line_checked hc hu
  rw [neg_neg] at hh
  have ht := moved hc hx hy
  rw [test,Bool.and_eq_true] at hc
  have he := Calyx.sound hc.2 hu
  rw [show Calyx.arg (center side) Alder.radius (-z) = arg side x y by
    cases side <;> norm_num [Calyx.arg,center,Alder.radius,z,project,arg,base] <;> ring,abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hh he))).trans (by norm_num))

end
end VortexM2.Larch
