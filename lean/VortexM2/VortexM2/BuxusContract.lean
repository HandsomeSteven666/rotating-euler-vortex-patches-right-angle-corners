import VortexM2.BuxusCheck2
import VortexM2.BuxusCheck3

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

open Myrica (outer site column)
open Calyx (image value)
open Willow (Close)

theorem passed (hm : m ∈ Icc 2 3) (hj : j < 8) : valid m j = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37

def original (m j : ℕ) (y : ℝ) : ℂ :=
  ⟨value (rowR m j) (digits j) (localY j y),value (rowI m j) (digits j) (localY j y)⟩

theorem loc (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hf : Fits j y) :
    ‖Maple.vector m F (site y)-original m j y‖ ≤ 1/2^75 := by
  by_cases h : j = 5
  · subst j
    exact (Maple.accurate hp.near (by decide : 6 < 10) (far hf hy)).trans (by norm_num)
  simp only [original,rowR,rowI,digits,localY,if_neg h]
  exact Myrica.direction hp hy

theorem pair (hp : Profile m F M) (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1)
    (hf : Fits j y) :
    Close (Maple.vector m F (site y)) (v m j (atZ j y)) 2 (1/2^74) := by
  have hc := passed hp.order hj
  simp only [valid,Bool.and_eq_true] at hc
  have hu := inside hy hf
  have hz := covered hf
  have ha := along_local hj hy hf
  have he := aligned hc.1.2 hu hz ha
  have hh := aligned hc.2 hu hz ha
  have ht := Aster.turn_bound hp hy true
  rw [shift,norm_neg,Maple.pick_norm] at ht
  refine Willow.close ht ?_ (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (loc hp hy hf) (Complex.norm_le_abs_re_add_abs_im _)).trans ?_)
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add le_rfl (add_le_add he hh)).trans (by norm_num)

theorem angle (hp : Profile m F M) (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1)
    (hf : Fits j y) :
    Close (↑(site y/m:ℝ)) (eAt m j (atZ j y)) (3/10) (1/2^74) := by
  have hc := passed hp.order hj
  simp only [valid,Bool.and_eq_true] at hc
  have ha := aligned hc.1.1 hy (covered hf) (along hj hy hf)
  have he := Myrica.small_angle hp hy
  refine Willow.close he.exact ?_ (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he.gap le_rfl).trans ?_)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add le_rfl ha).trans (by norm_num)

end
end VortexM2.Buxus
