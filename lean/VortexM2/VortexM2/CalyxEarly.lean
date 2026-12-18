import VortexM2.CalyxGeometry
import VortexM2.CalyxMargin

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

set_option maxHeartbeats 2000000

theorem cell0 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 0 x-1 ∈ Icc (knot 0) (knot (0+1))) (ht : In q0 (place 0 x-1)) :
    GoalAt m 0 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align0 t20 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align0 t30 hx (by decide) hs ht

theorem cell1 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 0 x-1 ∈ Icc (knot 1) (knot (1+1))) (ht : In q1 (place 0 x-1)) :
    GoalAt m 0 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align1 t21 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align1 t31 hx (by decide) hs ht

theorem cell2 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 0 x-1 ∈ Icc (knot 2) (knot (2+1))) (ht : In q2 (place 0 x-1)) :
    GoalAt m 0 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align2 t22 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align2 t32 hx (by decide) hs ht

theorem cell3 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 1 x-1 ∈ Icc (knot 2) (knot (2+1))) (ht : In q3 (place 1 x-1)) :
    GoalAt m 1 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align3 t23 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align3 t33 hx (by decide) hs ht

theorem cell4 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 1 x-1 ∈ Icc (knot 3) (knot (3+1))) (ht : In q4 (place 1 x-1)) :
    GoalAt m 1 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align4 t24 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align4 t34 hx (by decide) hs ht

theorem cell5 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 2 x-1 ∈ Icc (knot 4) (knot (4+1))) (ht : In q5 (place 2 x-1)) :
    GoalAt m 2 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align5 t25 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align5 t35 hx (by decide) hs ht

theorem cell6 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : place 2 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In q6 (place 2 x-1)) :
    GoalAt m 2 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact goal ⟨le_rfl,by decide⟩ align6 t26 hx (by decide) hs ht
  · exact goal ⟨by decide,le_rfl⟩ align6 t36 hx (by decide) hs ht

theorem early (hm : m ∈ Icc 2 3) (hi : i < 3) (hx : x ∈ Icc (-1:ℝ) 1) : GoalAt m i x := by
  have he := Grove.in_window i hx
  interval_cases i
  · have hl := log2
    norm_num [edge,mem_Icc,l2] at he hl
    rcases le_total (place 0 x-1) (1/4) with hv|hv
    · apply cell0 hm hx <;> norm_num [knot,In,q0,mem_Icc] <;> (try constructor) <;> linarith
    rcases le_total (place 0 x-1) (1/2) with hw|hw
    · apply cell1 hm hx <;> norm_num [knot,In,q1,mem_Icc] <;> (try constructor) <;> linarith
    · apply cell2 hm hx <;> norm_num [knot,In,q2,mem_Icc] <;> (try constructor) <;> linarith
  · have hl := log2
    norm_num [edge,mem_Icc,l2] at he hl
    rcases le_total (place 1 x-1) 1 with hv|hv
    · apply cell3 hm hx <;> norm_num [knot,In,q3,mem_Icc] <;> (try constructor) <;> linarith
    · apply cell4 hm hx <;> norm_num [knot,In,q4,mem_Icc] <;> (try constructor) <;> linarith
  · have hl := log96
    norm_num [edge,mem_Icc,l96] at he hl
    rcases le_total (place 2 x-1) 4 with hv|hv
    · apply cell5 hm hx <;> norm_num [knot,In,q5,mem_Icc] <;> (try constructor) <;> linarith
    · apply cell6 hm hx <;> norm_num [knot,In,q6,mem_Icc] <;> (try constructor) <;> linarith

end
end VortexM2.Calyx
