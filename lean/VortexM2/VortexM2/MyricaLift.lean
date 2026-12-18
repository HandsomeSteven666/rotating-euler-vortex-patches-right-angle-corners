import VortexM2.MyricaAngle

open Set hiding prod
namespace VortexM2.Myrica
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

open Tamarix (pointX restricts restricts_ok)
open Flax (Range)
open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
open Cassis (Input shape_ok)
variable {entry : Input} {pan : Range} {a₀ b₁ : ℤ}

def height (p : Input) := p.rows.length-1

theorem rows (p : Input) : p.data.length ≤ height p+1 := by
  rw [Input.data,height,List.length_map]
  omega

def slopeCode (q : Range) (p : Input) :=
  Block.plus 152 (2*p.degree+1) ((Pine.grid 152 (2*p.degree+1) p.degree (height p) true p.data).scale 72)
    ((grad 152 (2*p.degree+1) p.degree (height p) 0 p.data).scale q.span)

def crossSection (p : Input) :=
  Frond.Block.plus 152 (diagonal 152 p.degree (height p) 0 p.data)
    ((Frond.cheb 152 104 (Salix.entries p.sample)).scale (-2))

def plane (q : Range) (p : Input) (a b : ℤ) (r : Poly) :=
  Cedar.test 152 (2*p.degree+1) 16384 (2^22) (slopeCode q p) &&
    Frond.Block.test 152 257 (2^15) (crossSection p) &&
    restricts a b 0 512 r (Salix.entries p.sample) 1

theorem slope_ok :
    Exact 152 (2*entry.degree+1) (slopeCode pan entry) (fun x y => 4*drift entry.data pan.span 72 x y) := by
  have hd : entry.data.length ≤ height entry+1 := by simpa using rows entry
  rw [slopeCode,grad_eq]
  simpa only [Int.cast_one,Int.cast_ofNat] using
    drift_ok (by decide : 0 < 152) (by omega : 0 < 2*entry.degree+1) (shape_ok entry) hd pan.span 72



theorem diag_ok :
    Frond.Exact 152 (crossSection entry)
      (fun x => 2^112*(entry.atPoint x (-x)-Calyx.value (Salix.entries entry.sample) 110 x)) := by
  have hd : 0+entry.data.length ≤ height entry+1 := by simpa using rows entry
  have he := Frond.exact_cheb 152 (p₀:=Salix.entries entry.sample) (D:=104) (Frond.length _ _)
  apply ((diagonal_ok (shape_ok entry) hd 152).plus (he.scale (-2))).congr
  intro x
  rw [Input.atPoint,Calyx.value]
  push_cast
  ring

theorem moved (hb : 0 < (pan.span:ℝ)) (hc : plane pan entry a₀ b₁ p = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let z := project pan.span 72 x y
    |entry.atPoint x y-entry.atPoint (-z) z| ≤ 1/2^81 := by
  simp only [plane,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |drift entry.data pan.span 72 u v| ≤ 2^34 := by
    have ht := (slope_ok (pan:=pan) (entry:=entry)).bound hc.1.1 hu hv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    push_cast at ht
    linarith only [ht]
  have ht := transport hb (by norm_num : (0:ℝ)<72) hx hy hh
  dsimp only at ht ⊢
  rw [Input.atPoint,Input.atPoint,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^110)]
  have hu : 2/((pan.span:ℝ)+72) ≤ 2/72 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hb])
  exact (div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hu
    (by norm_num))) (by norm_num)).trans (by norm_num)

theorem line_checked (hc : plane pan entry a₀ b₁ p = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x (-x)-Calyx.value (Salix.entries entry.sample) 110 x| ≤ 1/2^88 := by
  simp only [plane,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := (diag_ok (entry:=entry)).bound hc.1.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^112)] at hh
  push_cast at hh
  linarith only [hh]

theorem plane_sound (hb : 0 < (pan.span:ℝ)) (hc : plane pan entry a₀ b₁ p = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry.atPoint x y-Calyx.value p 120 (pointX a₀ b₁ (-project pan.span 72 x y))| ≤ 1/2^80 := by
  let z := project pan.span 72 x y
  have hz : z ∈ Icc (-1:ℝ) 1 := project_range hb (by norm_num) hx hy
  have hu : -z ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith only [hz.1,hz.2]
  have hh := line_checked hc hu
  rw [neg_neg] at hh
  have ht := moved hb hc hx hy
  rw [plane,Bool.and_eq_true] at hc
  have he := restricts_ok hc.2 hu
  rw [show pointX 0 512 (-z) = -z by norm_num [pointX];ring,Int.cast_one,one_mul,abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hh he))).trans (by norm_num))

end
end VortexM2.Myrica
