import VortexM2.CassisRestore

open Set hiding prod
namespace VortexM2.Cassis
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

open Flax (Range)
open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
structure Input where
  degree : ℕ
  rows : List ℕ
  sample : ℕ

def Input.data (p : Input) : Grid := p.rows.map (Graded.unpack (p.degree+1))

def Input.atPoint (p : Input) (x y : ℝ) := value 0 p.data x y/2^110

def arg (q : Range) (x y : ℝ) := (-544-q.mid+320*y-q.span*x)/1024

def originX (q : Range) : ℤ := 2*(-544-q.mid)
def radiusX (q : Range) : ℤ := -2*(320+q.span)

def slopeCode (q : Range) (p : Input) :=
  Block.plus 152 (2*p.degree+1) ((Pine.grid 152 (2*p.degree+1) p.degree 50 true p.data).scale 320)
    ((grad 152 (2*p.degree+1) p.degree 50 0 p.data).scale q.span)

def crossSection (p : Input) :=
  Frond.Block.plus 152 (diagonal 152 p.degree 50 0 p.data)
    ((Frond.cheb 152 76 (Calyx.row p.sample)).scale (-2))

def plane (q : Range) (p : Input) (r : Poly) :=
  decide (p.rows.length ≤ 51) &&
    Cedar.test 152 (2*p.degree+1) 10605 (2^23) (slopeCode q p) &&
    Frond.Block.test 152 205 (2^15) (crossSection p) &&
    Holly.check (originX q) (radiusX q) r (Calyx.row p.sample) 110 1

theorem shape_ok (p : Input) : shape p.degree p.data := by
  intro q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  exact Frond.length _ _

variable {entry : Input} {pan : Range}

theorem slope_ok (hv : entry.rows.length ≤ 51) :
    Exact 152 (2*entry.degree+1) (slopeCode pan entry) (fun x y => 4*drift entry.data pan.span 320 x y) := by
  have hd : entry.data.length ≤ 50+1 := by simpa [Input.data] using hv
  rw [slopeCode,grad_eq]
  simpa only [Int.cast_one,Int.cast_ofNat] using
    drift_ok (by decide : 0 < 152) (by omega : 0 < 2*entry.degree+1) (shape_ok entry) hd pan.span 320



theorem diag_ok (hv : entry.rows.length ≤ 51) :
    Frond.Exact 152 (crossSection entry)
      (fun x => 2^112*(entry.atPoint x (-x)-Calyx.value (Calyx.row entry.sample) 110 x)) := by
  have hd : 0+entry.data.length ≤ 50+1 := by simpa [Input.data] using hv
  have he := Frond.exact_cheb 152 (p₀:=Calyx.row entry.sample) (D:=76) (Frond.length _ _)
  apply ((diagonal_ok (shape_ok entry) hd 152).plus (he.scale (-2))).congr
  intro x
  rw [Input.atPoint,Calyx.value]
  push_cast
  ring

theorem moved (hb : 0 < (pan.span:ℝ)) (hc : plane pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let z := project pan.span 320 x y
    |entry.atPoint x y-entry.atPoint (-z) z| ≤ 1/2^82 := by
  simp only [plane,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |drift entry.data pan.span 320 u v| ≤ 2^35 := by
    have ht := (slope_ok (pan:=pan) hc.1.1.1).bound hc.1.1.2 hu hv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    push_cast at ht
    linarith only [ht]
  have ht := transport hb (by norm_num : (0:ℝ)<320) hx hy hh
  dsimp only at ht ⊢
  rw [Input.atPoint,Input.atPoint,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^110)]
  have hu : 2/((pan.span:ℝ)+320) ≤ 2/320 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hb])
  exact (div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hu
    (by norm_num))) (by norm_num)).trans (by norm_num)

theorem line_checked (hc : plane pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x (-x)-Calyx.value (Calyx.row entry.sample) 110 x| ≤ 1/2^89 := by
  simp only [plane,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := (diag_ok hc.1.1.1).bound hc.1.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^112)] at hh
  push_cast at hh
  linarith only [hh]

theorem plane_sound (hb : 0 < (pan.span:ℝ)) (hc : plane pan entry p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x y-Calyx.value p 120 (arg pan x y)| ≤ 1/2^81 := by
  let z := project pan.span 320 x y
  have hz : z ∈ Icc (-1:ℝ) 1 :=
    project_range hb (by norm_num) hx hy
  have hu : -z ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hz.1,hz.2]
  have hh := line_checked hc hu
  rw [neg_neg] at hh
  have ht := moved hb hc hx hy
  rw [plane,Bool.and_eq_true] at hc
  have he := Holly.sound hc.2 hu
  rw [Int.cast_one,one_mul] at he
  rw [show Holly.arg (originX pan) (radiusX pan) (-z) = arg pan x y by
    unfold Holly.arg originX radiusX z project arg
    push_cast
    have hn : (pan.span:ℝ)+320 ≠ 0 := by linarith only [hb]
    field_simp
    ring,abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hh he))).trans (by norm_num))

end
end VortexM2.Cassis
