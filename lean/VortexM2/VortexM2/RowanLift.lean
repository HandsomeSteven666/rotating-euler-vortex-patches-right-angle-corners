import VortexM2.LarchIntegral

open Set hiding prod
namespace VortexM2.Rowan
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

open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
structure Input where
  rows : List ℕ
  sample : ℕ

def Input.data (p : Input) : Grid := p.rows.map (Graded.unpack 16)

def Input.atPoint (p : Input) (x y : ℝ) := value 0 p.data x y/2^110

def arg (x y : ℝ) := (43+400*y-21*x)/512

def center : ℤ := 43*2^103
def radius : ℤ := -(421*2^103)

def slopeCode (p : Input) :=
  Block.plus 144 31 ((Pine.grid 144 31 15 36 true p.data).scale 400)
    ((grad 144 31 15 36 0 p.data).scale 21)

def crossSection (p : Input) :=
  Frond.Block.plus 144 (diagonal 144 15 36 0 p.data)
    ((Frond.cheb 144 76 (Calyx.row p.sample)).scale (-8))

def test (p : Input) (r : Poly) :=
  decide (p.rows.length ≤ 37) &&
    Cedar.test 144 31 2263 (2^21) (slopeCode p) &&
    Frond.Block.test 144 153 (2^15) (crossSection p) &&
    Calyx.check center radius r 120 p.sample

theorem shape_ok (p : Input) : shape 15 p.data := by
  intro q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  exact Frond.length _ _

variable {entry : Input}

theorem slope_ok (hv : entry.rows.length ≤ 37) :
    Exact 144 31 (slopeCode entry) (fun x y => 4*drift entry.data 21 400 x y) := by
  have hd : entry.data.length ≤ 36+1 := by simpa [Input.data] using hv
  rw [slopeCode,grad_eq]
  simpa only [Int.cast_one,Int.cast_ofNat] using
    drift_ok (by decide : 0 < 144) (by decide : 0 < 31) (shape_ok entry) hd 21 400



theorem diag_ok (hv : entry.rows.length ≤ 37) :
    Frond.Exact 144 (crossSection entry)
      (fun x => 2^112*(entry.atPoint x (-x)-Calyx.image entry.sample x)) := by
  have hd : 0+entry.data.length ≤ 36+1 := by simpa [Input.data] using hv
  have he := Frond.exact_cheb 144 (p₀:=Calyx.row entry.sample) (D:=76) (Frond.length _ _)
  apply ((diagonal_ok (shape_ok entry) hd 144).plus (he.scale (-8))).congr
  intro x
  rw [Input.atPoint,Calyx.image]
  push_cast
  ring

theorem moved (hc : test entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let z := project 21 400 x y
    |entry.atPoint x y-entry.atPoint (-z) z| ≤ 1/2^86 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |drift entry.data 21 400 u v| ≤ 2^31 := by
    have ht := (slope_ok hc.1.1.1).bound hc.1.1.2 hu hv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    push_cast at ht
    linarith only [ht]
  have ht := transport (by norm_num : (0:ℝ)<21) (by norm_num : (0:ℝ)<400) hx hy hh
  dsimp only at ht ⊢
  rw [Input.atPoint,Input.atPoint,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^110)]
  exact (div_le_div_of_nonneg_right ht (by norm_num)).trans (by norm_num)

theorem line_checked (hc : test entry p = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x (-x)-Calyx.image entry.sample x| ≤ 1/2^89 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := (diag_ok hc.1.1.1).bound hc.1.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^112)] at hh
  push_cast at hh
  linarith only [hh]

theorem sound (hc : test entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x y-Calyx.value p 120 (arg x y)| ≤ 1/2^81 := by
  let z := project 21 400 x y
  have hz : z ∈ Icc (-1:ℝ) 1 :=
    project_range (by norm_num) (by norm_num) hx hy
  have hu : -z ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hz.1,hz.2]
  have hh := line_checked hc hu
  rw [neg_neg] at hh
  have ht := moved hc hx hy
  rw [test,Bool.and_eq_true] at hc
  have he := Calyx.sound hc.2 hu
  rw [show Calyx.arg center radius (-z) = arg x y by
    unfold Calyx.arg center radius z project arg
    push_cast
    ring,abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hh he))).trans (by norm_num))

end
end VortexM2.Rowan
