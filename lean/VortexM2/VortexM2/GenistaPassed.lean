import VortexM2.GenistaCheck20
import VortexM2.GenistaCheck22
import VortexM2.GenistaCheck24
import VortexM2.GenistaCheck30
import VortexM2.GenistaCheck32
import VortexM2.GenistaCheck34

open Filter Set
namespace VortexM2.Genista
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

theorem passed (hm : m ∈ Icc 2 3) (hi : i < 7) :
    check m i 0 11 = true ∧ check m i 11 10 = true ∧ check m i 21 10 = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · interval_cases i
    · exact ⟨c2_0_0,c2_0_1,c2_0_2⟩
    · exact ⟨c2_1_0,c2_1_1,c2_1_2⟩
    · exact ⟨c2_2_0,c2_2_1,c2_2_2⟩
    · exact ⟨c2_3_0,c2_3_1,c2_3_2⟩
    · exact ⟨c2_4_0,c2_4_1,c2_4_2⟩
    · exact ⟨c2_5_0,c2_5_1,c2_5_2⟩
    · exact ⟨c2_6_0,c2_6_1,c2_6_2⟩
  · interval_cases i
    · exact ⟨c3_0_0,c3_0_1,c3_0_2⟩
    · exact ⟨c3_1_0,c3_1_1,c3_1_2⟩
    · exact ⟨c3_2_0,c3_2_1,c3_2_2⟩
    · exact ⟨c3_3_0,c3_3_1,c3_3_2⟩
    · exact ⟨c3_4_0,c3_4_1,c3_4_2⟩
    · exact ⟨c3_5_0,c3_5_1,c3_5_2⟩
    · exact ⟨c3_6_0,c3_6_1,c3_6_2⟩

theorem linked (hm : m ∈ Icc 2 3) (hi : i < 6) : joint m i = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · interval_cases i
    · exact j2_0
    · exact j2_1
    · exact j2_2
    · exact j2_3
    · exact j2_4
    · exact j2_5
  · interval_cases i
    · exact j3_0
    · exact j3_1
    · exact j3_2
    · exact j3_3
    · exact j3_4
    · exact j3_5

theorem valid (hm : m ∈ Icc 2 3) (hi : i < 7) (hn : n < 31) :
    Petal.bounded (task m i n) 305 (2^142) = true := by
  have hh := passed hm hi
  simp only [check,List.all_eq_true,List.mem_range,add_zero] at hh
  rcases lt_or_ge n 11 with h|h
  · exact hh.1 _ h
  rcases lt_or_ge n 21 with he|he
  · simpa only [Nat.sub_add_cancel h] using hh.2.1 (n-11) (by omega)
  simpa only [Nat.sub_add_cancel he] using hh.2.2 (n-21) (by omega)

end
end VortexM2.Genista
