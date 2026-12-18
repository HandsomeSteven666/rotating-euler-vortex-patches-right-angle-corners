import VortexM2.OrchidTiles
import VortexM2.OrchidData3

namespace VortexM2.Orchid

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
set_option Elab.async false

theorem h3_10_0 : tableTest 3 6 tile10 bank3_10 = true := by decide +kernel
theorem h3_10_1 : reTest 3 6 tile10 bank3_10 = true := by decide +kernel
theorem h3_10_2 : imTest 3 6 tile10 bank3_10 = true := by decide +kernel
theorem h3_10_3 : freqTest 6 tile10 bank3_10 = true := by decide +kernel
theorem h3_10_4 : sinTest 3 6 tile10 bank3_10 = true := by decide +kernel
theorem h3_10_5 : modeTest 3 6 tile10 bank3_10 0 = true := by decide +kernel
theorem h3_10_6 : modeTest 3 6 tile10 bank3_10 1 = true := by decide +kernel
theorem h3_10_7 : modeTest 3 6 tile10 bank3_10 2 = true := by decide +kernel
theorem h3_10_8 : modeTest 3 6 tile10 bank3_10 3 = true := by decide +kernel
theorem h3_10_9 : modeTest 3 6 tile10 bank3_10 4 = true := by decide +kernel
theorem h3_10_10 : modeTest 3 6 tile10 bank3_10 5 = true := by decide +kernel
theorem h3_10_11 : modeTest 3 6 tile10 bank3_10 6 = true := by decide +kernel
theorem h3_10_12 : modeTest 3 6 tile10 bank3_10 7 = true := by decide +kernel
theorem h3_10_13 : modeTest 3 6 tile10 bank3_10 8 = true := by decide +kernel
theorem h3_10_14 : modeTest 3 6 tile10 bank3_10 9 = true := by decide +kernel

theorem valid3_10 : Valid 3 6 6 6 tile10 bank3_10 := by
  refine ⟨h3_10_0,h3_10_1,h3_10_2,h3_10_3,h3_10_4,?_,verify3_10⟩
  intro n hn
  interval_cases n
  · exact h3_10_5
  · exact h3_10_6
  · exact h3_10_7
  · exact h3_10_8
  · exact h3_10_9
  · exact h3_10_10
  · exact h3_10_11
  · exact h3_10_12
  · exact h3_10_13
  · exact h3_10_14

theorem h3_11_0 : tableTest 3 6 tile11 bank3_11 = true := by decide +kernel
theorem h3_11_1 : reTest 3 7 tile11 bank3_11 = true := by decide +kernel
theorem h3_11_2 : imTest 3 7 tile11 bank3_11 = true := by decide +kernel
theorem h3_11_3 : freqTest 6 tile11 bank3_11 = true := by decide +kernel
theorem h3_11_4 : sinTest 3 6 tile11 bank3_11 = true := by decide +kernel
theorem h3_11_5 : modeTest 3 6 tile11 bank3_11 0 = true := by decide +kernel
theorem h3_11_6 : modeTest 3 6 tile11 bank3_11 1 = true := by decide +kernel
theorem h3_11_7 : modeTest 3 6 tile11 bank3_11 2 = true := by decide +kernel
theorem h3_11_8 : modeTest 3 6 tile11 bank3_11 3 = true := by decide +kernel
theorem h3_11_9 : modeTest 3 6 tile11 bank3_11 4 = true := by decide +kernel
theorem h3_11_10 : modeTest 3 6 tile11 bank3_11 5 = true := by decide +kernel
theorem h3_11_11 : modeTest 3 6 tile11 bank3_11 6 = true := by decide +kernel
theorem h3_11_12 : modeTest 3 6 tile11 bank3_11 7 = true := by decide +kernel
theorem h3_11_13 : modeTest 3 6 tile11 bank3_11 8 = true := by decide +kernel
theorem h3_11_14 : modeTest 3 6 tile11 bank3_11 9 = true := by decide +kernel

theorem valid3_11 : Valid 3 6 7 6 tile11 bank3_11 := by
  refine ⟨h3_11_0,h3_11_1,h3_11_2,h3_11_3,h3_11_4,?_,verify3_11⟩
  intro n hn
  interval_cases n
  · exact h3_11_5
  · exact h3_11_6
  · exact h3_11_7
  · exact h3_11_8
  · exact h3_11_9
  · exact h3_11_10
  · exact h3_11_11
  · exact h3_11_12
  · exact h3_11_13
  · exact h3_11_14

theorem h3_12_0 : tableTest 3 7 tile12 bank3_12 = true := by decide +kernel
theorem h3_12_1 : reTest 3 7 tile12 bank3_12 = true := by decide +kernel
theorem h3_12_2 : imTest 3 7 tile12 bank3_12 = true := by decide +kernel
theorem h3_12_3 : freqTest 6 tile12 bank3_12 = true := by decide +kernel
theorem h3_12_4 : sinTest 3 6 tile12 bank3_12 = true := by decide +kernel
theorem h3_12_5 : modeTest 3 6 tile12 bank3_12 0 = true := by decide +kernel
theorem h3_12_6 : modeTest 3 6 tile12 bank3_12 1 = true := by decide +kernel
theorem h3_12_7 : modeTest 3 6 tile12 bank3_12 2 = true := by decide +kernel
theorem h3_12_8 : modeTest 3 6 tile12 bank3_12 3 = true := by decide +kernel
theorem h3_12_9 : modeTest 3 6 tile12 bank3_12 4 = true := by decide +kernel
theorem h3_12_10 : modeTest 3 6 tile12 bank3_12 5 = true := by decide +kernel
theorem h3_12_11 : modeTest 3 6 tile12 bank3_12 6 = true := by decide +kernel
theorem h3_12_12 : modeTest 3 6 tile12 bank3_12 7 = true := by decide +kernel
theorem h3_12_13 : modeTest 3 6 tile12 bank3_12 8 = true := by decide +kernel
theorem h3_12_14 : modeTest 3 6 tile12 bank3_12 9 = true := by decide +kernel

theorem valid3_12 : Valid 3 7 7 6 tile12 bank3_12 := by
  refine ⟨h3_12_0,h3_12_1,h3_12_2,h3_12_3,h3_12_4,?_,verify3_12⟩
  intro n hn
  interval_cases n
  · exact h3_12_5
  · exact h3_12_6
  · exact h3_12_7
  · exact h3_12_8
  · exact h3_12_9
  · exact h3_12_10
  · exact h3_12_11
  · exact h3_12_12
  · exact h3_12_13
  · exact h3_12_14

theorem h3_13_0 : tableTest 3 7 tile13 bank3_13 = true := by decide +kernel
theorem h3_13_1 : reTest 3 7 tile13 bank3_13 = true := by decide +kernel
theorem h3_13_2 : imTest 3 7 tile13 bank3_13 = true := by decide +kernel
theorem h3_13_3 : freqTest 7 tile13 bank3_13 = true := by decide +kernel
theorem h3_13_4 : sinTest 3 7 tile13 bank3_13 = true := by decide +kernel
theorem h3_13_5 : modeTest 3 7 tile13 bank3_13 0 = true := by decide +kernel
theorem h3_13_6 : modeTest 3 7 tile13 bank3_13 1 = true := by decide +kernel
theorem h3_13_7 : modeTest 3 7 tile13 bank3_13 2 = true := by decide +kernel
theorem h3_13_8 : modeTest 3 7 tile13 bank3_13 3 = true := by decide +kernel
theorem h3_13_9 : modeTest 3 7 tile13 bank3_13 4 = true := by decide +kernel
theorem h3_13_10 : modeTest 3 7 tile13 bank3_13 5 = true := by decide +kernel
theorem h3_13_11 : modeTest 3 7 tile13 bank3_13 6 = true := by decide +kernel
theorem h3_13_12 : modeTest 3 7 tile13 bank3_13 7 = true := by decide +kernel
theorem h3_13_13 : modeTest 3 7 tile13 bank3_13 8 = true := by decide +kernel
theorem h3_13_14 : modeTest 3 7 tile13 bank3_13 9 = true := by decide +kernel

theorem valid3_13 : Valid 3 7 7 7 tile13 bank3_13 := by
  refine ⟨h3_13_0,h3_13_1,h3_13_2,h3_13_3,h3_13_4,?_,verify3_13⟩
  intro n hn
  interval_cases n
  · exact h3_13_5
  · exact h3_13_6
  · exact h3_13_7
  · exact h3_13_8
  · exact h3_13_9
  · exact h3_13_10
  · exact h3_13_11
  · exact h3_13_12
  · exact h3_13_13
  · exact h3_13_14

theorem h3_14_0 : tableTest 3 7 tile14 bank3_14 = true := by decide +kernel
theorem h3_14_1 : reTest 3 8 tile14 bank3_14 = true := by decide +kernel
theorem h3_14_2 : imTest 3 8 tile14 bank3_14 = true := by decide +kernel
theorem h3_14_3 : freqTest 7 tile14 bank3_14 = true := by decide +kernel
theorem h3_14_4 : sinTest 3 7 tile14 bank3_14 = true := by decide +kernel
theorem h3_14_5 : modeTest 3 7 tile14 bank3_14 0 = true := by decide +kernel
theorem h3_14_6 : modeTest 3 7 tile14 bank3_14 1 = true := by decide +kernel
theorem h3_14_7 : modeTest 3 7 tile14 bank3_14 2 = true := by decide +kernel
theorem h3_14_8 : modeTest 3 7 tile14 bank3_14 3 = true := by decide +kernel
theorem h3_14_9 : modeTest 3 7 tile14 bank3_14 4 = true := by decide +kernel
theorem h3_14_10 : modeTest 3 7 tile14 bank3_14 5 = true := by decide +kernel
theorem h3_14_11 : modeTest 3 7 tile14 bank3_14 6 = true := by decide +kernel
theorem h3_14_12 : modeTest 3 7 tile14 bank3_14 7 = true := by decide +kernel
theorem h3_14_13 : modeTest 3 7 tile14 bank3_14 8 = true := by decide +kernel
theorem h3_14_14 : modeTest 3 7 tile14 bank3_14 9 = true := by decide +kernel

theorem valid3_14 : Valid 3 7 8 7 tile14 bank3_14 := by
  refine ⟨h3_14_0,h3_14_1,h3_14_2,h3_14_3,h3_14_4,?_,verify3_14⟩
  intro n hn
  interval_cases n
  · exact h3_14_5
  · exact h3_14_6
  · exact h3_14_7
  · exact h3_14_8
  · exact h3_14_9
  · exact h3_14_10
  · exact h3_14_11
  · exact h3_14_12
  · exact h3_14_13
  · exact h3_14_14

theorem h3_15_0 : tableTest 3 7 tile15 bank3_15 = true := by decide +kernel
theorem h3_15_1 : reTest 3 8 tile15 bank3_15 = true := by decide +kernel
theorem h3_15_2 : imTest 3 8 tile15 bank3_15 = true := by decide +kernel
theorem h3_15_3 : freqTest 8 tile15 bank3_15 = true := by decide +kernel
theorem h3_15_4 : sinTest 3 8 tile15 bank3_15 = true := by decide +kernel
theorem h3_15_5 : modeTest 3 8 tile15 bank3_15 0 = true := by decide +kernel
theorem h3_15_6 : modeTest 3 8 tile15 bank3_15 1 = true := by decide +kernel
theorem h3_15_7 : modeTest 3 8 tile15 bank3_15 2 = true := by decide +kernel
theorem h3_15_8 : modeTest 3 8 tile15 bank3_15 3 = true := by decide +kernel
theorem h3_15_9 : modeTest 3 8 tile15 bank3_15 4 = true := by decide +kernel
theorem h3_15_10 : modeTest 3 8 tile15 bank3_15 5 = true := by decide +kernel
theorem h3_15_11 : modeTest 3 8 tile15 bank3_15 6 = true := by decide +kernel
theorem h3_15_12 : modeTest 3 8 tile15 bank3_15 7 = true := by decide +kernel
theorem h3_15_13 : modeTest 3 8 tile15 bank3_15 8 = true := by decide +kernel
theorem h3_15_14 : modeTest 3 8 tile15 bank3_15 9 = true := by decide +kernel

theorem valid3_15 : Valid 3 7 8 8 tile15 bank3_15 := by
  refine ⟨h3_15_0,h3_15_1,h3_15_2,h3_15_3,h3_15_4,?_,verify3_15⟩
  intro n hn
  interval_cases n
  · exact h3_15_5
  · exact h3_15_6
  · exact h3_15_7
  · exact h3_15_8
  · exact h3_15_9
  · exact h3_15_10
  · exact h3_15_11
  · exact h3_15_12
  · exact h3_15_13
  · exact h3_15_14

theorem h3_16_0 : tableTest 3 8 tile16 bank3_16 = true := by decide +kernel
theorem h3_16_1 : reTest 3 8 tile16 bank3_16 = true := by decide +kernel
theorem h3_16_2 : imTest 3 8 tile16 bank3_16 = true := by decide +kernel
theorem h3_16_3 : freqTest 8 tile16 bank3_16 = true := by decide +kernel
theorem h3_16_4 : sinTest 3 8 tile16 bank3_16 = true := by decide +kernel
theorem h3_16_5 : modeTest 3 8 tile16 bank3_16 0 = true := by decide +kernel
theorem h3_16_6 : modeTest 3 8 tile16 bank3_16 1 = true := by decide +kernel
theorem h3_16_7 : modeTest 3 8 tile16 bank3_16 2 = true := by decide +kernel
theorem h3_16_8 : modeTest 3 8 tile16 bank3_16 3 = true := by decide +kernel
theorem h3_16_9 : modeTest 3 8 tile16 bank3_16 4 = true := by decide +kernel
theorem h3_16_10 : modeTest 3 8 tile16 bank3_16 5 = true := by decide +kernel
theorem h3_16_11 : modeTest 3 8 tile16 bank3_16 6 = true := by decide +kernel
theorem h3_16_12 : modeTest 3 8 tile16 bank3_16 7 = true := by decide +kernel
theorem h3_16_13 : modeTest 3 8 tile16 bank3_16 8 = true := by decide +kernel
theorem h3_16_14 : modeTest 3 8 tile16 bank3_16 9 = true := by decide +kernel

theorem valid3_16 : Valid 3 8 8 8 tile16 bank3_16 := by
  refine ⟨h3_16_0,h3_16_1,h3_16_2,h3_16_3,h3_16_4,?_,verify3_16⟩
  intro n hn
  interval_cases n
  · exact h3_16_5
  · exact h3_16_6
  · exact h3_16_7
  · exact h3_16_8
  · exact h3_16_9
  · exact h3_16_10
  · exact h3_16_11
  · exact h3_16_12
  · exact h3_16_13
  · exact h3_16_14

theorem h3_17_0 : tableTest 3 8 tile17 bank3_17 = true := by decide +kernel
theorem h3_17_1 : reTest 3 9 tile17 bank3_17 = true := by decide +kernel
theorem h3_17_2 : imTest 3 9 tile17 bank3_17 = true := by decide +kernel
theorem h3_17_3 : freqTest 8 tile17 bank3_17 = true := by decide +kernel
theorem h3_17_4 : sinTest 3 8 tile17 bank3_17 = true := by decide +kernel
theorem h3_17_5 : modeTest 3 8 tile17 bank3_17 0 = true := by decide +kernel
theorem h3_17_6 : modeTest 3 8 tile17 bank3_17 1 = true := by decide +kernel
theorem h3_17_7 : modeTest 3 8 tile17 bank3_17 2 = true := by decide +kernel
theorem h3_17_8 : modeTest 3 8 tile17 bank3_17 3 = true := by decide +kernel
theorem h3_17_9 : modeTest 3 8 tile17 bank3_17 4 = true := by decide +kernel
theorem h3_17_10 : modeTest 3 8 tile17 bank3_17 5 = true := by decide +kernel
theorem h3_17_11 : modeTest 3 8 tile17 bank3_17 6 = true := by decide +kernel
theorem h3_17_12 : modeTest 3 8 tile17 bank3_17 7 = true := by decide +kernel
theorem h3_17_13 : modeTest 3 8 tile17 bank3_17 8 = true := by decide +kernel
theorem h3_17_14 : modeTest 3 8 tile17 bank3_17 9 = true := by decide +kernel

theorem valid3_17 : Valid 3 8 9 8 tile17 bank3_17 := by
  refine ⟨h3_17_0,h3_17_1,h3_17_2,h3_17_3,h3_17_4,?_,verify3_17⟩
  intro n hn
  interval_cases n
  · exact h3_17_5
  · exact h3_17_6
  · exact h3_17_7
  · exact h3_17_8
  · exact h3_17_9
  · exact h3_17_10
  · exact h3_17_11
  · exact h3_17_12
  · exact h3_17_13
  · exact h3_17_14

theorem h3_18_0 : tableTest 3 8 tile18 bank3_18 = true := by decide +kernel
theorem h3_18_1 : reTest 3 9 tile18 bank3_18 = true := by decide +kernel
theorem h3_18_2 : imTest 3 9 tile18 bank3_18 = true := by decide +kernel
theorem h3_18_3 : freqTest 9 tile18 bank3_18 = true := by decide +kernel
theorem h3_18_4 : sinTest 3 9 tile18 bank3_18 = true := by decide +kernel
theorem h3_18_5 : modeTest 3 9 tile18 bank3_18 0 = true := by decide +kernel
theorem h3_18_6 : modeTest 3 9 tile18 bank3_18 1 = true := by decide +kernel
theorem h3_18_7 : modeTest 3 9 tile18 bank3_18 2 = true := by decide +kernel
theorem h3_18_8 : modeTest 3 9 tile18 bank3_18 3 = true := by decide +kernel
theorem h3_18_9 : modeTest 3 9 tile18 bank3_18 4 = true := by decide +kernel
theorem h3_18_10 : modeTest 3 9 tile18 bank3_18 5 = true := by decide +kernel
theorem h3_18_11 : modeTest 3 9 tile18 bank3_18 6 = true := by decide +kernel
theorem h3_18_12 : modeTest 3 9 tile18 bank3_18 7 = true := by decide +kernel
theorem h3_18_13 : modeTest 3 9 tile18 bank3_18 8 = true := by decide +kernel
theorem h3_18_14 : modeTest 3 9 tile18 bank3_18 9 = true := by decide +kernel

theorem valid3_18 : Valid 3 8 9 9 tile18 bank3_18 := by
  refine ⟨h3_18_0,h3_18_1,h3_18_2,h3_18_3,h3_18_4,?_,verify3_18⟩
  intro n hn
  interval_cases n
  · exact h3_18_5
  · exact h3_18_6
  · exact h3_18_7
  · exact h3_18_8
  · exact h3_18_9
  · exact h3_18_10
  · exact h3_18_11
  · exact h3_18_12
  · exact h3_18_13
  · exact h3_18_14

theorem h3_19_0 : tableTest 3 9 tile19 bank3_19 = true := by decide +kernel
theorem h3_19_1 : reTest 3 9 tile19 bank3_19 = true := by decide +kernel
theorem h3_19_2 : imTest 3 9 tile19 bank3_19 = true := by decide +kernel
theorem h3_19_3 : freqTest 9 tile19 bank3_19 = true := by decide +kernel
theorem h3_19_4 : sinTest 3 9 tile19 bank3_19 = true := by decide +kernel
theorem h3_19_5 : modeTest 3 9 tile19 bank3_19 0 = true := by decide +kernel
theorem h3_19_6 : modeTest 3 9 tile19 bank3_19 1 = true := by decide +kernel
theorem h3_19_7 : modeTest 3 9 tile19 bank3_19 2 = true := by decide +kernel
theorem h3_19_8 : modeTest 3 9 tile19 bank3_19 3 = true := by decide +kernel
theorem h3_19_9 : modeTest 3 9 tile19 bank3_19 4 = true := by decide +kernel
theorem h3_19_10 : modeTest 3 9 tile19 bank3_19 5 = true := by decide +kernel
theorem h3_19_11 : modeTest 3 9 tile19 bank3_19 6 = true := by decide +kernel
theorem h3_19_12 : modeTest 3 9 tile19 bank3_19 7 = true := by decide +kernel
theorem h3_19_13 : modeTest 3 9 tile19 bank3_19 8 = true := by decide +kernel
theorem h3_19_14 : modeTest 3 9 tile19 bank3_19 9 = true := by decide +kernel

theorem valid3_19 : Valid 3 9 9 9 tile19 bank3_19 := by
  refine ⟨h3_19_0,h3_19_1,h3_19_2,h3_19_3,h3_19_4,?_,verify3_19⟩
  intro n hn
  interval_cases n
  · exact h3_19_5
  · exact h3_19_6
  · exact h3_19_7
  · exact h3_19_8
  · exact h3_19_9
  · exact h3_19_10
  · exact h3_19_11
  · exact h3_19_12
  · exact h3_19_13
  · exact h3_19_14

end VortexM2.Orchid
