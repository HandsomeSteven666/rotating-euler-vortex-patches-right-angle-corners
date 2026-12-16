import VortexM2.PrismRows2N2
import VortexM2.PrismRows2N23
import VortexM2.PrismRows2N44
import VortexM2.PrismRows2N65
import VortexM2.PrismRows2N86
import VortexM2.PrismRows2N107
import VortexM2.PrismRows3N2
import VortexM2.PrismRows3N23
import VortexM2.PrismRows3N44
import VortexM2.PrismRows3N65
import VortexM2.PrismRows3N86
import VortexM2.PrismRows3N107

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

theorem glue {m a n k : ℕ} (h : Block m a n) (g : Block m (a+n) k) :
    Block m a (n+k) := by
  intro i
  by_cases hi : i.val < n
  · exact h ⟨i.val,hi⟩
  have ht := g ⟨i.val-n,by omega⟩
  dsimp only at ht
  rwa [show a+n+(i.val-n)=a+i.val by omega] at ht

theorem bank2 : Block 2 2 126 :=
  (@glue 2 2 63 63
    (@glue 2 2 31 32
      (@glue 2 2 15 16
        (@glue 2 2 7 8
          (@glue 2 2 3 4
            (@glue 2 2 1 2 rows2N2 (@glue 2 3 1 1 rows2N3 rows2N4))
            (@glue 2 5 2 2 (@glue 2 5 1 1 rows2N5 rows2N6) (@glue 2 7 1 1 rows2N7 rows2N8)))
          (@glue 2 9 4 4
            (@glue 2 9 2 2 (@glue 2 9 1 1 rows2N9 rows2N10) (@glue 2 11 1 1 rows2N11 rows2N12))
            (@glue 2 13 2 2 (@glue 2 13 1 1 rows2N13 rows2N14) (@glue 2 15 1 1 rows2N15 rows2N16))))
        (@glue 2 17 8 8
          (@glue 2 17 4 4
            (@glue 2 17 2 2 (@glue 2 17 1 1 rows2N17 rows2N18) (@glue 2 19 1 1 rows2N19 rows2N20))
            (@glue 2 21 2 2 (@glue 2 21 1 1 rows2N21 rows2N22) (@glue 2 23 1 1 rows2N23 rows2N24)))
          (@glue 2 25 4 4
            (@glue 2 25 2 2 (@glue 2 25 1 1 rows2N25 rows2N26) (@glue 2 27 1 1 rows2N27 rows2N28))
            (@glue 2 29 2 2 (@glue 2 29 1 1 rows2N29 rows2N30) (@glue 2 31 1 1 rows2N31 rows2N32)))))
      (@glue 2 33 16 16
        (@glue 2 33 8 8
          (@glue 2 33 4 4
            (@glue 2 33 2 2 (@glue 2 33 1 1 rows2N33 rows2N34) (@glue 2 35 1 1 rows2N35 rows2N36))
            (@glue 2 37 2 2 (@glue 2 37 1 1 rows2N37 rows2N38) (@glue 2 39 1 1 rows2N39 rows2N40)))
          (@glue 2 41 4 4
            (@glue 2 41 2 2 (@glue 2 41 1 1 rows2N41 rows2N42) (@glue 2 43 1 1 rows2N43 rows2N44))
            (@glue 2 45 2 2 (@glue 2 45 1 1 rows2N45 rows2N46) (@glue 2 47 1 1 rows2N47 rows2N48))))
        (@glue 2 49 8 8
          (@glue 2 49 4 4
            (@glue 2 49 2 2 (@glue 2 49 1 1 rows2N49 rows2N50) (@glue 2 51 1 1 rows2N51 rows2N52))
            (@glue 2 53 2 2 (@glue 2 53 1 1 rows2N53 rows2N54) (@glue 2 55 1 1 rows2N55 rows2N56)))
          (@glue 2 57 4 4
            (@glue 2 57 2 2 (@glue 2 57 1 1 rows2N57 rows2N58) (@glue 2 59 1 1 rows2N59 rows2N60))
            (@glue 2 61 2 2 (@glue 2 61 1 1 rows2N61 rows2N62) (@glue 2 63 1 1 rows2N63 rows2N64))))))
    (@glue 2 65 31 32
      (@glue 2 65 15 16
        (@glue 2 65 7 8
          (@glue 2 65 3 4
            (@glue 2 65 1 2 rows2N65 (@glue 2 66 1 1 rows2N66 rows2N67))
            (@glue 2 68 2 2 (@glue 2 68 1 1 rows2N68 rows2N69) (@glue 2 70 1 1 rows2N70 rows2N71)))
          (@glue 2 72 4 4
            (@glue 2 72 2 2 (@glue 2 72 1 1 rows2N72 rows2N73) (@glue 2 74 1 1 rows2N74 rows2N75))
            (@glue 2 76 2 2 (@glue 2 76 1 1 rows2N76 rows2N77) (@glue 2 78 1 1 rows2N78 rows2N79))))
        (@glue 2 80 8 8
          (@glue 2 80 4 4
            (@glue 2 80 2 2 (@glue 2 80 1 1 rows2N80 rows2N81) (@glue 2 82 1 1 rows2N82 rows2N83))
            (@glue 2 84 2 2 (@glue 2 84 1 1 rows2N84 rows2N85) (@glue 2 86 1 1 rows2N86 rows2N87)))
          (@glue 2 88 4 4
            (@glue 2 88 2 2 (@glue 2 88 1 1 rows2N88 rows2N89) (@glue 2 90 1 1 rows2N90 rows2N91))
            (@glue 2 92 2 2 (@glue 2 92 1 1 rows2N92 rows2N93) (@glue 2 94 1 1 rows2N94 rows2N95)))))
      (@glue 2 96 16 16
        (@glue 2 96 8 8
          (@glue 2 96 4 4
            (@glue 2 96 2 2 (@glue 2 96 1 1 rows2N96 rows2N97) (@glue 2 98 1 1 rows2N98 rows2N99))
            (@glue 2 100 2 2 (@glue 2 100 1 1 rows2N100 rows2N101) (@glue 2 102 1 1 rows2N102 rows2N103)))
          (@glue 2 104 4 4
            (@glue 2 104 2 2 (@glue 2 104 1 1 rows2N104 rows2N105) (@glue 2 106 1 1 rows2N106 rows2N107))
            (@glue 2 108 2 2 (@glue 2 108 1 1 rows2N108 rows2N109) (@glue 2 110 1 1 rows2N110 rows2N111))))
        (@glue 2 112 8 8
          (@glue 2 112 4 4
            (@glue 2 112 2 2 (@glue 2 112 1 1 rows2N112 rows2N113) (@glue 2 114 1 1 rows2N114 rows2N115))
            (@glue 2 116 2 2 (@glue 2 116 1 1 rows2N116 rows2N117) (@glue 2 118 1 1 rows2N118 rows2N119)))
          (@glue 2 120 4 4
            (@glue 2 120 2 2 (@glue 2 120 1 1 rows2N120 rows2N121) (@glue 2 122 1 1 rows2N122 rows2N123))
            (@glue 2 124 2 2 (@glue 2 124 1 1 rows2N124 rows2N125) (@glue 2 126 1 1 rows2N126 rows2N127)))))))

theorem bank3 : Block 3 2 126 :=
  (@glue 3 2 63 63
    (@glue 3 2 31 32
      (@glue 3 2 15 16
        (@glue 3 2 7 8
          (@glue 3 2 3 4
            (@glue 3 2 1 2 rows3N2 (@glue 3 3 1 1 rows3N3 rows3N4))
            (@glue 3 5 2 2 (@glue 3 5 1 1 rows3N5 rows3N6) (@glue 3 7 1 1 rows3N7 rows3N8)))
          (@glue 3 9 4 4
            (@glue 3 9 2 2 (@glue 3 9 1 1 rows3N9 rows3N10) (@glue 3 11 1 1 rows3N11 rows3N12))
            (@glue 3 13 2 2 (@glue 3 13 1 1 rows3N13 rows3N14) (@glue 3 15 1 1 rows3N15 rows3N16))))
        (@glue 3 17 8 8
          (@glue 3 17 4 4
            (@glue 3 17 2 2 (@glue 3 17 1 1 rows3N17 rows3N18) (@glue 3 19 1 1 rows3N19 rows3N20))
            (@glue 3 21 2 2 (@glue 3 21 1 1 rows3N21 rows3N22) (@glue 3 23 1 1 rows3N23 rows3N24)))
          (@glue 3 25 4 4
            (@glue 3 25 2 2 (@glue 3 25 1 1 rows3N25 rows3N26) (@glue 3 27 1 1 rows3N27 rows3N28))
            (@glue 3 29 2 2 (@glue 3 29 1 1 rows3N29 rows3N30) (@glue 3 31 1 1 rows3N31 rows3N32)))))
      (@glue 3 33 16 16
        (@glue 3 33 8 8
          (@glue 3 33 4 4
            (@glue 3 33 2 2 (@glue 3 33 1 1 rows3N33 rows3N34) (@glue 3 35 1 1 rows3N35 rows3N36))
            (@glue 3 37 2 2 (@glue 3 37 1 1 rows3N37 rows3N38) (@glue 3 39 1 1 rows3N39 rows3N40)))
          (@glue 3 41 4 4
            (@glue 3 41 2 2 (@glue 3 41 1 1 rows3N41 rows3N42) (@glue 3 43 1 1 rows3N43 rows3N44))
            (@glue 3 45 2 2 (@glue 3 45 1 1 rows3N45 rows3N46) (@glue 3 47 1 1 rows3N47 rows3N48))))
        (@glue 3 49 8 8
          (@glue 3 49 4 4
            (@glue 3 49 2 2 (@glue 3 49 1 1 rows3N49 rows3N50) (@glue 3 51 1 1 rows3N51 rows3N52))
            (@glue 3 53 2 2 (@glue 3 53 1 1 rows3N53 rows3N54) (@glue 3 55 1 1 rows3N55 rows3N56)))
          (@glue 3 57 4 4
            (@glue 3 57 2 2 (@glue 3 57 1 1 rows3N57 rows3N58) (@glue 3 59 1 1 rows3N59 rows3N60))
            (@glue 3 61 2 2 (@glue 3 61 1 1 rows3N61 rows3N62) (@glue 3 63 1 1 rows3N63 rows3N64))))))
    (@glue 3 65 31 32
      (@glue 3 65 15 16
        (@glue 3 65 7 8
          (@glue 3 65 3 4
            (@glue 3 65 1 2 rows3N65 (@glue 3 66 1 1 rows3N66 rows3N67))
            (@glue 3 68 2 2 (@glue 3 68 1 1 rows3N68 rows3N69) (@glue 3 70 1 1 rows3N70 rows3N71)))
          (@glue 3 72 4 4
            (@glue 3 72 2 2 (@glue 3 72 1 1 rows3N72 rows3N73) (@glue 3 74 1 1 rows3N74 rows3N75))
            (@glue 3 76 2 2 (@glue 3 76 1 1 rows3N76 rows3N77) (@glue 3 78 1 1 rows3N78 rows3N79))))
        (@glue 3 80 8 8
          (@glue 3 80 4 4
            (@glue 3 80 2 2 (@glue 3 80 1 1 rows3N80 rows3N81) (@glue 3 82 1 1 rows3N82 rows3N83))
            (@glue 3 84 2 2 (@glue 3 84 1 1 rows3N84 rows3N85) (@glue 3 86 1 1 rows3N86 rows3N87)))
          (@glue 3 88 4 4
            (@glue 3 88 2 2 (@glue 3 88 1 1 rows3N88 rows3N89) (@glue 3 90 1 1 rows3N90 rows3N91))
            (@glue 3 92 2 2 (@glue 3 92 1 1 rows3N92 rows3N93) (@glue 3 94 1 1 rows3N94 rows3N95)))))
      (@glue 3 96 16 16
        (@glue 3 96 8 8
          (@glue 3 96 4 4
            (@glue 3 96 2 2 (@glue 3 96 1 1 rows3N96 rows3N97) (@glue 3 98 1 1 rows3N98 rows3N99))
            (@glue 3 100 2 2 (@glue 3 100 1 1 rows3N100 rows3N101) (@glue 3 102 1 1 rows3N102 rows3N103)))
          (@glue 3 104 4 4
            (@glue 3 104 2 2 (@glue 3 104 1 1 rows3N104 rows3N105) (@glue 3 106 1 1 rows3N106 rows3N107))
            (@glue 3 108 2 2 (@glue 3 108 1 1 rows3N108 rows3N109) (@glue 3 110 1 1 rows3N110 rows3N111))))
        (@glue 3 112 8 8
          (@glue 3 112 4 4
            (@glue 3 112 2 2 (@glue 3 112 1 1 rows3N112 rows3N113) (@glue 3 114 1 1 rows3N114 rows3N115))
            (@glue 3 116 2 2 (@glue 3 116 1 1 rows3N116 rows3N117) (@glue 3 118 1 1 rows3N118 rows3N119)))
          (@glue 3 120 4 4
            (@glue 3 120 2 2 (@glue 3 120 1 1 rows3N120 rows3N121) (@glue 3 122 1 1 rows3N122 rows3N123))
            (@glue 3 124 2 2 (@glue 3 124 1 1 rows3N124 rows3N125) (@glue 3 126 1 1 rows3N126 rows3N127)))))))

def Fit (m : ℕ) := ∀ i : Fin 126, 1000000 ≤ (sample m (2+i.val)).a
instance (m : ℕ) : Decidable (Fit m) := by unfold Fit;infer_instance

theorem fit2 : Fit 2 := by decide +kernel
theorem fit3 : Fit 3 := by decide +kernel

theorem ready {i : ℕ} (hm : m = 2 ∨ m = 3) (hi : i ∈ Ico 2 128) :
    1000000 ≤ (sample m i).a ∧ pass m i = true := by
  obtain ⟨hl,hu⟩ := hi
  have h : Fit m ∧ Block m 2 126 := by
    rcases hm with rfl|rfl
    · exact ⟨fit2,bank2⟩
    exact ⟨fit3,bank3⟩
  have ha := h.1 ⟨i-2,by omega⟩
  have hb := h.2 ⟨i-2,by omega⟩
  dsimp only at ha hb
  rw [Nat.add_sub_of_le hl] at ha hb
  exact ⟨ha,hb⟩

end
end VortexM2.Prism
