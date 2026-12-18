import VortexM2.OrchidMatch0
import VortexM2.OrchidCompare
import VortexM2.OrchidChecks2_0
import VortexM2.OrchidChecks3_0

open Set
namespace VortexM2.Orchid
noncomputable section
open Graded (edge place)
open Sap (knot)
open Calyx (In log96 l96)
open Grove (span splitAt)
variable {x : ℝ} {m : ℕ}
set_option maxHeartbeats 3000000

theorem part0 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 3 x) ∈ Icc (knot 0) (knot (0+1)))
    (hj : place 3 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile0.chart (place 3 x-1)) :
    GoalAt m 3 0 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match0 valid2_0 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match0 valid3_0 hx hs hj ht

theorem part1 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 3 x) ∈ Icc (knot 1) (knot (1+1)))
    (hj : place 3 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile1.chart (place 3 x-1)) :
    GoalAt m 3 1 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match1 valid2_1 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match1 valid3_1 hx hs hj ht

theorem part2 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 1) (knot (1+1)))
    (hj : place 4 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile2.chart (place 4 x-1)) :
    GoalAt m 4 1 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match2 valid2_2 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match2 valid3_2 hx hs hj ht

theorem part3 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 2) (knot (2+1)))
    (hj : place 4 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile3.chart (place 4 x-1)) :
    GoalAt m 4 2 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match3 valid2_3 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match3 valid3_3 hx hs hj ht

theorem part4 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 3) (knot (3+1)))
    (hj : place 4 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile4.chart (place 4 x-1)) :
    GoalAt m 4 3 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match4 valid2_4 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match4 valid3_4 hx hs hj ht

theorem part5 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 3) (knot (3+1)))
    (hj : place 5 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile5.chart (place 5 x-1)) :
    GoalAt m 5 3 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match5 valid2_5 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match5 valid3_5 hx hs hj ht

theorem part6 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 4) (knot (4+1)))
    (hj : place 5 x-1 ∈ Icc (knot 5) (knot (5+1))) (ht : In tile6.chart (place 5 x-1)) :
    GoalAt m 5 4 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match6 valid2_6 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match6 valid3_6 hx hs hj ht

theorem part7 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 4) (knot (4+1)))
    (hj : place 5 x-1 ∈ Icc (knot 6) (knot (6+1))) (ht : In tile7.chart (place 5 x-1)) :
    GoalAt m 5 4 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match7 valid2_7 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match7 valid3_7 hx hs hj ht

theorem part8 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 5) (knot (5+1)))
    (hj : place 5 x-1 ∈ Icc (knot 6) (knot (6+1))) (ht : In tile8.chart (place 5 x-1)) :
    GoalAt m 5 5 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match8 valid2_8 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match8 valid3_8 hx hs hj ht

theorem part9 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 6 x) ∈ Icc (knot 5) (knot (5+1)))
    (hj : place 6 x-1 ∈ Icc (knot 6) (knot (6+1))) (ht : In tile9.chart (place 6 x-1)) :
    GoalAt m 6 5 x := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact conclude Pollen.profile2 (by decide) (by decide) match9 valid2_9 hx hs hj ht
  · exact conclude Pollen.profile3 (by decide) (by decide) match9 valid3_9 hx hs hj ht

theorem band3_0 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 3 x) ∈ Icc (knot 0) (knot (0+1))) :
    GoalAt m 3 0 x := by
  have hl := log96
  have he := Grove.in_window 3 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part0 hm hx hs <;> norm_num [knot,In,tile0,mem_Icc] <;> (try constructor) <;> linarith

theorem band3_1 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 3 x) ∈ Icc (knot 1) (knot (1+1))) :
    GoalAt m 3 1 x := by
  have hl := log96
  have he := Grove.in_window 3 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part1 hm hx hs <;> norm_num [knot,In,tile1,mem_Icc] <;> (try constructor) <;> linarith

theorem band4_1 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 1) (knot (1+1))) :
    GoalAt m 4 1 x := by
  have hl := log96
  have he := Grove.in_window 4 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part2 hm hx hs <;> norm_num [knot,In,tile2,mem_Icc] <;> (try constructor) <;> linarith

theorem band4_2 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 2) (knot (2+1))) :
    GoalAt m 4 2 x := by
  have hl := log96
  have he := Grove.in_window 4 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part3 hm hx hs <;> norm_num [knot,In,tile3,mem_Icc] <;> (try constructor) <;> linarith

theorem band4_3 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 4 x) ∈ Icc (knot 3) (knot (3+1))) :
    GoalAt m 4 3 x := by
  have hl := log96
  have he := Grove.in_window 4 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part4 hm hx hs <;> norm_num [knot,In,tile4,mem_Icc] <;> (try constructor) <;> linarith

theorem band5_3 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 3) (knot (3+1))) :
    GoalAt m 5 3 x := by
  have hl := log96
  have he := Grove.in_window 5 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part5 hm hx hs <;> norm_num [knot,In,tile5,mem_Icc] <;> (try constructor) <;> linarith

theorem band5_4 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 4) (knot (4+1))) :
    GoalAt m 5 4 x := by
  have hl := log96
  have he := Grove.in_window 5 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  rcases le_total (place 5 x-1) 8 with hh|hh
  · apply part6 hm hx hs <;> norm_num [knot,In,tile6,mem_Icc] <;> (try constructor) <;> linarith
  · apply part7 hm hx hs <;> norm_num [knot,In,tile7,mem_Icc] <;> (try constructor) <;> linarith

theorem band5_5 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 5 x) ∈ Icc (knot 5) (knot (5+1))) :
    GoalAt m 5 5 x := by
  have hl := log96
  have he := Grove.in_window 5 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part8 hm hx hs <;> norm_num [knot,In,tile8,mem_Icc] <;> (try constructor) <;> linarith

theorem band6_5 (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hs : span (place 6 x) ∈ Icc (knot 5) (knot (5+1))) :
    GoalAt m 6 5 x := by
  have hl := log96
  have he := Grove.in_window 6 hx
  have ht := hs
  norm_num [mem_Icc,knot,span,splitAt,edge,l96] at he ht hl
  apply part9 hm hx hs <;> norm_num [knot,In,tile9,mem_Icc] <;> (try constructor) <;> linarith

end
end VortexM2.Orchid
