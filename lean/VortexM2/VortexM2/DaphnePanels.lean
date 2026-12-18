import VortexM2.DaphneData20
import VortexM2.DaphneData22
import VortexM2.DaphneData24
import VortexM2.DaphneData26
import VortexM2.DaphneData30
import VortexM2.DaphneData32
import VortexM2.DaphneData34
import VortexM2.DaphneData36

open Filter Set
namespace VortexM2.Daphne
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
open Buxus (atZ Fits cut index)
open Laburnum (atX)

def payload : ℕ → ℕ → Bool → ℕ
  | 2, 0, false => t200
  | 2, 0, true => t201
  | 2, 1, false => t210
  | 2, 1, true => t211
  | 2, 2, false => t220
  | 2, 2, true => t221
  | 2, 3, false => t230
  | 2, 3, true => t231
  | 2, 4, false => t240
  | 2, 4, true => t241
  | 2, 5, false => t250
  | 2, 5, true => t251
  | 2, 6, true => t261
  | 2, 7, true => t271
  | 3, 0, false => t300
  | 3, 0, true => t301
  | 3, 1, false => t310
  | 3, 1, true => t311
  | 3, 2, false => t320
  | 3, 2, true => t321
  | 3, 3, false => t330
  | 3, 3, true => t331
  | 3, 4, false => t340
  | 3, 4, true => t341
  | 3, 5, false => t350
  | 3, 5, true => t351
  | 3, 6, true => t361
  | 3, 7, true => t371
  | _, _, _ => 0

theorem front (hm : m ∈ Icc 2 3) (hj : j < 8) :
    ∃ w, valid m j true w (payload m j true) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact ⟨w201,v201⟩
  · exact ⟨w211,v211⟩
  · exact ⟨w221,v221⟩
  · exact ⟨w231,v231⟩
  · exact ⟨w241,v241⟩
  · exact ⟨w251,v251⟩
  · exact ⟨w261,v261⟩
  · exact ⟨w271,v271⟩
  · exact ⟨w301,v301⟩
  · exact ⟨w311,v311⟩
  · exact ⟨w321,v321⟩
  · exact ⟨w331,v331⟩
  · exact ⟨w341,v341⟩
  · exact ⟨w351,v351⟩
  · exact ⟨w361,v361⟩
  · exact ⟨w371,v371⟩

theorem outer (hm : m ∈ Icc 2 3) (hj : j < 6) :
    ∃ w, valid m j false w (payload m j false) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact ⟨w200,v200⟩
  · exact ⟨w210,v210⟩
  · exact ⟨w220,v220⟩
  · exact ⟨w230,v230⟩
  · exact ⟨w240,v240⟩
  · exact ⟨w250,v250⟩
  · exact ⟨w300,v300⟩
  · exact ⟨w310,v310⟩
  · exact ⟨w320,v320⟩
  · exact ⟨w330,v330⟩
  · exact ⟨w340,v340⟩
  · exact ⟨w350,v350⟩

def image (m j : ℕ) (p : Bool) (y : ℝ) :=
  atX (payload m j p) (atZ j y)
def adj (m j k : ℕ) (y : ℝ) :=
  image m j true y-image m (k+2) true y+image m j false y

theorem accurate (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hj : j < 6) (hk : k ∈ Icc 4 5) (ha : Laburnum.range j (site y) 96)
    (hb : Laburnum.range k (site y) (Real.exp 2)) :
    |Genista.correction m F (site y) j k-adj m j k y| ≤ 3/10^15 := by
  have hl : k+2 < 8 := by obtain ⟨_,_⟩ := hk;omega
  have hn : ¬k+2 < 6 := by obtain ⟨_,_⟩ := hk;omega
  have hf : Fits j y := by simpa only [Fits,index,cut,if_pos hj] using ha
  have hg : Fits (k+2) y := by simpa [Fits,index,cut,hn,Aster.topX] using hb
  obtain ⟨_,h₁⟩ := front hp.order (show j < 8 by omega)
  obtain ⟨_,h₂⟩ := front hp.order hl
  obtain ⟨_,h₃⟩ := outer hp.order hj
  have h₄ := apply_valid hp (by omega : j < 8) hy hf h₁
  have h₅ := apply_valid hp hl hy hg h₂
  have h₆ := apply_valid hp (by omega : j < 8) hy hf h₃
  simp only [realValue,if_true,if_false,Bool.false_eq_true,cut,if_pos hj,if_neg hn,
    index,Nat.add_sub_cancel,Aster.topX,abs_le] at h₄ h₅ h₆
  rw [Genista.correction,adj,image,image,image,abs_le]
  constructor <;> linarith only [h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

end
end VortexM2.Daphne
