import VortexM2.FlaxAxis

open Set hiding prod
namespace VortexM2.Flax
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

def Input.data (p : Input) : Grid := p.rows.map (Graded.unpack 26)

def Input.atPoint (p : Input) (x y : ℝ) := value 0 p.data x y/2^110

def arg (q : Range) (x y : ℝ) := (-832-q.mid+800*y-q.span*x)/2048

def center (q : Range) : ℤ := (-832-q.mid)*2^101
def radiusX (q : Range) : ℤ := -(800+q.span)*2^101

def slopeCode (q : Range) (p : Input) :=
  Block.plus 152 51 ((Pine.grid 152 51 25 36 true p.data).scale 800)
    ((grad 152 51 25 36 0 p.data).scale q.span)

def crossSection (p : Input) :=
  Frond.Block.plus 152 (diagonal 152 25 36 0 p.data)
    ((Frond.cheb 152 76 (Calyx.row p.sample)).scale (-8))

def test (q : Range) (p : Input) (r : Poly) :=
  decide (p.rows.length ≤ 37) &&
    Cedar.test 152 51 3723 (2^24) (slopeCode q p) &&
    Frond.Block.test 152 153 (2^15) (crossSection p) &&
    Calyx.check (center q) (radiusX q) r 120 p.sample

theorem shape_ok (p : Input) : shape 25 p.data := by
  intro q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  exact Frond.length _ _

variable {entry : Input} {pan : Range}

theorem slope_ok (hv : entry.rows.length ≤ 37) :
    Exact 152 51 (slopeCode pan entry) (fun x y => 4*drift entry.data pan.span 800 x y) := by
  have hd : entry.data.length ≤ 36+1 := by simpa [Input.data] using hv
  rw [slopeCode,grad_eq]
  simpa only [Int.cast_one,Int.cast_ofNat] using
    drift_ok (by decide : 0 < 152) (by decide : 0 < 51) (shape_ok entry) hd pan.span 800



theorem diag_ok (hv : entry.rows.length ≤ 37) :
    Frond.Exact 152 (crossSection entry)
      (fun x => 2^112*(entry.atPoint x (-x)-Calyx.image entry.sample x)) := by
  have hd : 0+entry.data.length ≤ 36+1 := by simpa [Input.data] using hv
  have he := Frond.exact_cheb 152 (p₀:=Calyx.row entry.sample) (D:=76) (Frond.length _ _)
  apply ((diagonal_ok (shape_ok entry) hd 152).plus (he.scale (-8))).congr
  intro x
  rw [Input.atPoint,Calyx.image]
  push_cast
  ring

theorem moved (hb : Box pan) (hc : test pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let z := project pan.span 800 x y
    |entry.atPoint x y-entry.atPoint (-z) z| ≤ 1/2^83 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |drift entry.data pan.span 800 u v| ≤ 2^34 := by
    have ht := (slope_ok (pan:=pan) hc.1.1.1).bound hc.1.1.2 hu hv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    push_cast at ht
    linarith only [ht]
  have ht := transport hb.pos (by norm_num : (0:ℝ)<800) hx hy hh
  dsimp only at ht ⊢
  rw [Input.atPoint,Input.atPoint,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^110)]
  have hu : 2/((pan.span:ℝ)+800) ≤ 2/800 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hb.pos])
  exact (div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hu
    (by norm_num))) (by norm_num)).trans (by norm_num)

theorem line_checked (hc : test pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x (-x)-Calyx.image entry.sample x| ≤ 1/2^89 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := (diag_ok hc.1.1.1).bound hc.1.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^112)] at hh
  push_cast at hh
  linarith only [hh]

theorem sound (hb : Box pan) (hc : test pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x y-Calyx.value p 120 (arg pan x y)| ≤ 1/2^81 := by
  let z := project pan.span 800 x y
  have hz : z ∈ Icc (-1:ℝ) 1 :=
    project_range hb.pos (by norm_num) hx hy
  have hu : -z ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hz.1,hz.2]
  have hh := line_checked hc hu
  rw [neg_neg] at hh
  have ht := moved hb hc hx hy
  rw [test,Bool.and_eq_true] at hc
  have he := Calyx.sound hc.2 hu
  rw [show Calyx.arg (center pan) (radiusX pan) (-z) = arg pan x y by
    unfold Calyx.arg center radiusX z project arg
    push_cast
    have hn : (pan.span:ℝ)+800 ≠ 0 := by linarith only [hb.pos]
    field_simp
    ring,abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hh he))).trans (by norm_num))

end
end VortexM2.Flax
