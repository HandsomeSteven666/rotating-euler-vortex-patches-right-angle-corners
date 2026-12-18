import VortexM2.BuxusContract

open Filter Set
namespace VortexM2.Buxus
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Myrica (site)
open Willow (Close)
open Aster (topX)

def pointCode (j : ℕ) : ℤ := if j < 6 then 96*2^108 else 2397885798125951480325963417496995
def ratioCode (j : ℕ) : ℤ :=
  if j < 6 then 6760803201217223474649083762005 else 87837620749798149909259530816321

def point (j : ℕ) : ℝ := pointCode j/2^108
def ratio (j : ℕ) : ℝ := ratioCode j/2^108

set_option exponentiation.threshold 16384
set_option maxRecDepth 16384

theorem enclosure :
    (2397885798125951480325963417496995:ℝ)/2^108-1/2^96 ≤ topX ∧
    topX ≤ 2397885798125951480325963417496995/2^108+1/2^96 := by
  have he := Rowan.anchor_close
  rw [abs_le,Rowan.anchor,show Rowan.pivot = 9821740229123897263415146158067690223 by
    decide +kernel] at he
  unfold topX
  push_cast at he
  constructor <;> linarith only [he.1,he.2]

theorem point_ok (j : ℕ) : Close (cut j:ℂ) (point j:ℂ) 97 (1/2^74) := by
  constructor
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    unfold cut
    split <;> constructor <;> linarith only [enclosure.1,enclosure.2]
  · rw [Complex.norm_real,Real.norm_eq_abs]
    by_cases hj : j < 6 <;> norm_num [point,pointCode,hj,abs_le]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  by_cases hj : j < 6 <;> norm_num [point,pointCode,cut,hj]
  constructor <;> linarith only [enclosure.1,enclosure.2]

theorem ratio_ok (j : ℕ) : Close (↑(2/cut j:ℝ)) (ratio j:ℂ) (3/10) (1/2^74) := by
  have hp : 7 ≤ cut j := by unfold cut;split <;> linarith only [enclosure.1]
  have hn : 0 < cut j := by linarith only [hp]
  constructor
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/cut j),
      div_le_iff₀ hn]
    linarith only [hp]
  · rw [Complex.norm_real,Real.norm_eq_abs]
    by_cases hj : j < 6 <;> norm_num [ratio,ratioCode,hj,abs_le]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  rw [le_sub_iff_add_le,le_div_iff₀ hn,sub_le_iff_le_add,div_le_iff₀ hn]
  by_cases hj : j < 6 <;> norm_num [ratio,ratioCode,cut,hj]
  constructor <;> linarith only [enclosure.1,enclosure.2]

def speedAt (m j : ℕ) (p : Bool) (z : ℝ) := if p then ratio j else eAt m j z
def actual (d : ℝ) (m j : ℕ) (p : Bool) := if p then 2/cut j else d/m

theorem matched (hp : Profile m F M) (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1)
    (hf : Fits j y) (p : Bool) :
    Syringa.Match (site y/m) (actual (site y) m j p) (cut j)
      (eAt m j (atZ j y)) (speedAt m j p (atZ j y)) (point j)
      (Maple.vector m F (site y)) (v m j (atZ j y)) := by
  have he := angle hp hj hy hf
  refine ⟨⟨he.exact.trans (by norm_num),he.approx.trans (by norm_num),he.gap⟩,
    ?_,point_ok j,pair hp hj hy hf⟩
  cases p
  · exact he
  exact ratio_ok j

end
end VortexM2.Buxus
