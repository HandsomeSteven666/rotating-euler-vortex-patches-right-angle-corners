import VortexM2.OrchidMatch10
import VortexM2.OrchidCompare
import VortexM2.OrchidChecks2_10
import VortexM2.OrchidChecks3_10

open Set
namespace VortexM2.Orchid
noncomputable section
open Graded (edge place)
open Sap (knot)
open Calyx (In log96 l96)
open Grove (span splitAt)
variable {x : ℝ} {m : ℕ}
set_option maxHeartbeats 3000000

theorem part10 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 6 x) ∈ Icc (knot 6) (knot (6+1)))
    (hj : place 6 x-1 ∈ Icc (knot 6) (knot (6+1))) (ht : In tile10.chart (place 6 x-1)) :
    GoalAt m 6 6 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match10 valid2_10 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match10 valid3_10 hx hs hj ht

theorem part11 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 6 x) ∈ Icc (knot 6) (knot (6+1)))
    (hj : place 6 x-1 ∈ Icc (knot 7) (knot (7+1))) (ht : In tile11.chart (place 6 x-1)) :
    GoalAt m 6 6 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match11 valid2_11 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match11 valid3_11 hx hs hj ht

theorem part12 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 6) (knot (6+1)))
    (hj : place 7 x-1 ∈ Icc (knot 7) (knot (7+1))) (ht : In tile12.chart (place 7 x-1)) :
    GoalAt m 7 6 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match12 valid2_12 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match12 valid3_12 hx hs hj ht

theorem part13 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 7) (knot (7+1)))
    (hj : place 7 x-1 ∈ Icc (knot 7) (knot (7+1))) (ht : In tile13.chart (place 7 x-1)) :
    GoalAt m 7 7 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match13 valid2_13 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match13 valid3_13 hx hs hj ht

theorem part14 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 7) (knot (7+1)))
    (hj : place 7 x-1 ∈ Icc (knot 8) (knot (8+1))) (ht : In tile14.chart (place 7 x-1)) :
    GoalAt m 7 7 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match14 valid2_14 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match14 valid3_14 hx hs hj ht

theorem part15 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 8) (knot (8+1)))
    (hj : place 7 x-1 ∈ Icc (knot 8) (knot (8+1))) (ht : In tile15.chart (place 7 x-1)) :
    GoalAt m 7 8 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match15 valid2_15 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match15 valid3_15 hx hs hj ht

theorem part16 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 8 x) ∈ Icc (knot 8) (knot (8+1)))
    (hj : place 8 x-1 ∈ Icc (knot 8) (knot (8+1))) (ht : In tile16.chart (place 8 x-1)) :
    GoalAt m 8 8 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match16 valid2_16 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match16 valid3_16 hx hs hj ht

theorem part17 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 8 x) ∈ Icc (knot 8) (knot (8+1)))
    (hj : place 8 x-1 ∈ Icc (knot 9) (knot (9+1))) (ht : In tile17.chart (place 8 x-1)) :
    GoalAt m 8 8 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match17 valid2_17 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match17 valid3_17 hx hs hj ht

theorem part18 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 8 x) ∈ Icc (knot 9) (knot (9+1)))
    (hj : place 8 x-1 ∈ Icc (knot 9) (knot (9+1))) (ht : In tile18.chart (place 8 x-1)) :
    GoalAt m 8 9 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match18 valid2_18 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match18 valid3_18 hx hs hj ht

theorem part19 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 9 x) ∈ Icc (knot 9) (knot (9+1)))
    (hj : place 9 x-1 ∈ Icc (knot 9) (knot (9+1))) (ht : In tile19.chart (place 9 x-1)) :
    GoalAt m 9 9 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match19 valid2_19 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match19 valid3_19 hx hs hj ht

theorem band6_6 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 6 x) ∈ Icc (knot 6) (knot (6+1))) :
    GoalAt m 6 6 x := by
  have hl := log96
  have he := Grove.in_window 6 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  rcases le_total (place 6 x-1) 16 with hh|hh
  · apply part10 hm hx hs <;> norm_num [knot,In,tile10,mem_Icc] <;> (try constructor) <;> linarith
  · apply part11 hm hx hs <;> norm_num [knot,In,tile11,mem_Icc] <;> (try constructor) <;> linarith

theorem band7_6 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 6) (knot (6+1))) :
    GoalAt m 7 6 x := by
  have hl := log96
  have he := Grove.in_window 7 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part12 hm hx hs <;> norm_num [knot,In,tile12,mem_Icc] <;> (try constructor) <;> linarith

theorem band7_7 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 7) (knot (7+1))) :
    GoalAt m 7 7 x := by
  have hl := log96
  have he := Grove.in_window 7 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  rcases le_total (place 7 x-1) 32 with hh|hh
  · apply part13 hm hx hs <;> norm_num [knot,In,tile13,mem_Icc] <;> (try constructor) <;> linarith
  · apply part14 hm hx hs <;> norm_num [knot,In,tile14,mem_Icc] <;> (try constructor) <;> linarith

theorem band7_8 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 7 x) ∈ Icc (knot 8) (knot (8+1))) :
    GoalAt m 7 8 x := by
  have hl := log96
  have he := Grove.in_window 7 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part15 hm hx hs <;> norm_num [knot,In,tile15,mem_Icc] <;> (try constructor) <;> linarith

theorem band8_8 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 8 x) ∈ Icc (knot 8) (knot (8+1))) :
    GoalAt m 8 8 x := by
  have hl := log96
  have he := Grove.in_window 8 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  rcases le_total (place 8 x-1) 64 with hh|hh
  · apply part16 hm hx hs <;> norm_num [knot,In,tile16,mem_Icc] <;> (try constructor) <;> linarith
  · apply part17 hm hx hs <;> norm_num [knot,In,tile17,mem_Icc] <;> (try constructor) <;> linarith

theorem band8_9 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 8 x) ∈ Icc (knot 9) (knot (9+1))) :
    GoalAt m 8 9 x := by
  have hl := log96
  have he := Grove.in_window 8 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part18 hm hx hs <;> norm_num [knot,In,tile18,mem_Icc] <;> (try constructor) <;> linarith

theorem band9_9 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 9 x) ∈ Icc (knot 9) (knot (9+1))) :
    GoalAt m 9 9 x := by
  have hl := log96
  have he := Grove.in_window 9 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part19 hm hx hs <;> norm_num [knot,In,tile19,mem_Icc] <;> (try constructor) <;> linarith

end
end VortexM2.Orchid
