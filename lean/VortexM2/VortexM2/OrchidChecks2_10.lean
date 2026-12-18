import VortexM2.OrchidTiles
import VortexM2.OrchidData2

namespace VortexM2.Orchid

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
set_option Elab.async false

theorem h2_10_0 : tableTest 2 6 tile10 bank2_10 = true := by decide +kernel
theorem h2_10_1 : reTest 2 6 tile10 bank2_10 = true := by decide +kernel
theorem h2_10_2 : imTest 2 6 tile10 bank2_10 = true := by decide +kernel
theorem h2_10_3 : freqTest 6 tile10 bank2_10 = true := by decide +kernel
theorem h2_10_4 : sinTest 2 6 tile10 bank2_10 = true := by decide +kernel
theorem h2_10_5 : modeTest 2 6 tile10 bank2_10 0 = true := by decide +kernel
theorem h2_10_6 : modeTest 2 6 tile10 bank2_10 1 = true := by decide +kernel
theorem h2_10_7 : modeTest 2 6 tile10 bank2_10 2 = true := by decide +kernel
theorem h2_10_8 : modeTest 2 6 tile10 bank2_10 3 = true := by decide +kernel
theorem h2_10_9 : modeTest 2 6 tile10 bank2_10 4 = true := by decide +kernel
theorem h2_10_10 : modeTest 2 6 tile10 bank2_10 5 = true := by decide +kernel
theorem h2_10_11 : modeTest 2 6 tile10 bank2_10 6 = true := by decide +kernel
theorem h2_10_12 : modeTest 2 6 tile10 bank2_10 7 = true := by decide +kernel
theorem h2_10_13 : modeTest 2 6 tile10 bank2_10 8 = true := by decide +kernel
theorem h2_10_14 : modeTest 2 6 tile10 bank2_10 9 = true := by decide +kernel

theorem valid2_10 : Valid 2 6 6 6 tile10 bank2_10 := by
  refine ⟨h2_10_0,h2_10_1,h2_10_2,h2_10_3,h2_10_4,?_,verify2_10⟩
  intro n hn
  interval_cases n
  · exact h2_10_5
  · exact h2_10_6
  · exact h2_10_7
  · exact h2_10_8
  · exact h2_10_9
  · exact h2_10_10
  · exact h2_10_11
  · exact h2_10_12
  · exact h2_10_13
  · exact h2_10_14

theorem h2_11_0 : tableTest 2 6 tile11 bank2_11 = true := by decide +kernel
theorem h2_11_1 : reTest 2 7 tile11 bank2_11 = true := by decide +kernel
theorem h2_11_2 : imTest 2 7 tile11 bank2_11 = true := by decide +kernel
theorem h2_11_3 : freqTest 6 tile11 bank2_11 = true := by decide +kernel
theorem h2_11_4 : sinTest 2 6 tile11 bank2_11 = true := by decide +kernel
theorem h2_11_5 : modeTest 2 6 tile11 bank2_11 0 = true := by decide +kernel
theorem h2_11_6 : modeTest 2 6 tile11 bank2_11 1 = true := by decide +kernel
theorem h2_11_7 : modeTest 2 6 tile11 bank2_11 2 = true := by decide +kernel
theorem h2_11_8 : modeTest 2 6 tile11 bank2_11 3 = true := by decide +kernel
theorem h2_11_9 : modeTest 2 6 tile11 bank2_11 4 = true := by decide +kernel
theorem h2_11_10 : modeTest 2 6 tile11 bank2_11 5 = true := by decide +kernel
theorem h2_11_11 : modeTest 2 6 tile11 bank2_11 6 = true := by decide +kernel
theorem h2_11_12 : modeTest 2 6 tile11 bank2_11 7 = true := by decide +kernel
theorem h2_11_13 : modeTest 2 6 tile11 bank2_11 8 = true := by decide +kernel
theorem h2_11_14 : modeTest 2 6 tile11 bank2_11 9 = true := by decide +kernel

theorem valid2_11 : Valid 2 6 7 6 tile11 bank2_11 := by
  refine ⟨h2_11_0,h2_11_1,h2_11_2,h2_11_3,h2_11_4,?_,verify2_11⟩
  intro n hn
  interval_cases n
  · exact h2_11_5
  · exact h2_11_6
  · exact h2_11_7
  · exact h2_11_8
  · exact h2_11_9
  · exact h2_11_10
  · exact h2_11_11
  · exact h2_11_12
  · exact h2_11_13
  · exact h2_11_14

theorem h2_12_0 : tableTest 2 7 tile12 bank2_12 = true := by decide +kernel
theorem h2_12_1 : reTest 2 7 tile12 bank2_12 = true := by decide +kernel
theorem h2_12_2 : imTest 2 7 tile12 bank2_12 = true := by decide +kernel
theorem h2_12_3 : freqTest 6 tile12 bank2_12 = true := by decide +kernel
theorem h2_12_4 : sinTest 2 6 tile12 bank2_12 = true := by decide +kernel
theorem h2_12_5 : modeTest 2 6 tile12 bank2_12 0 = true := by decide +kernel
theorem h2_12_6 : modeTest 2 6 tile12 bank2_12 1 = true := by decide +kernel
theorem h2_12_7 : modeTest 2 6 tile12 bank2_12 2 = true := by decide +kernel
theorem h2_12_8 : modeTest 2 6 tile12 bank2_12 3 = true := by decide +kernel
theorem h2_12_9 : modeTest 2 6 tile12 bank2_12 4 = true := by decide +kernel
theorem h2_12_10 : modeTest 2 6 tile12 bank2_12 5 = true := by decide +kernel
theorem h2_12_11 : modeTest 2 6 tile12 bank2_12 6 = true := by decide +kernel
theorem h2_12_12 : modeTest 2 6 tile12 bank2_12 7 = true := by decide +kernel
theorem h2_12_13 : modeTest 2 6 tile12 bank2_12 8 = true := by decide +kernel
theorem h2_12_14 : modeTest 2 6 tile12 bank2_12 9 = true := by decide +kernel

theorem valid2_12 : Valid 2 7 7 6 tile12 bank2_12 := by
  refine ⟨h2_12_0,h2_12_1,h2_12_2,h2_12_3,h2_12_4,?_,verify2_12⟩
  intro n hn
  interval_cases n
  · exact h2_12_5
  · exact h2_12_6
  · exact h2_12_7
  · exact h2_12_8
  · exact h2_12_9
  · exact h2_12_10
  · exact h2_12_11
  · exact h2_12_12
  · exact h2_12_13
  · exact h2_12_14

theorem h2_13_0 : tableTest 2 7 tile13 bank2_13 = true := by decide +kernel
theorem h2_13_1 : reTest 2 7 tile13 bank2_13 = true := by decide +kernel
theorem h2_13_2 : imTest 2 7 tile13 bank2_13 = true := by decide +kernel
theorem h2_13_3 : freqTest 7 tile13 bank2_13 = true := by decide +kernel
theorem h2_13_4 : sinTest 2 7 tile13 bank2_13 = true := by decide +kernel
theorem h2_13_5 : modeTest 2 7 tile13 bank2_13 0 = true := by decide +kernel
theorem h2_13_6 : modeTest 2 7 tile13 bank2_13 1 = true := by decide +kernel
theorem h2_13_7 : modeTest 2 7 tile13 bank2_13 2 = true := by decide +kernel
theorem h2_13_8 : modeTest 2 7 tile13 bank2_13 3 = true := by decide +kernel
theorem h2_13_9 : modeTest 2 7 tile13 bank2_13 4 = true := by decide +kernel
theorem h2_13_10 : modeTest 2 7 tile13 bank2_13 5 = true := by decide +kernel
theorem h2_13_11 : modeTest 2 7 tile13 bank2_13 6 = true := by decide +kernel
theorem h2_13_12 : modeTest 2 7 tile13 bank2_13 7 = true := by decide +kernel
theorem h2_13_13 : modeTest 2 7 tile13 bank2_13 8 = true := by decide +kernel
theorem h2_13_14 : modeTest 2 7 tile13 bank2_13 9 = true := by decide +kernel

theorem valid2_13 : Valid 2 7 7 7 tile13 bank2_13 := by
  refine ⟨h2_13_0,h2_13_1,h2_13_2,h2_13_3,h2_13_4,?_,verify2_13⟩
  intro n hn
  interval_cases n
  · exact h2_13_5
  · exact h2_13_6
  · exact h2_13_7
  · exact h2_13_8
  · exact h2_13_9
  · exact h2_13_10
  · exact h2_13_11
  · exact h2_13_12
  · exact h2_13_13
  · exact h2_13_14

theorem h2_14_0 : tableTest 2 7 tile14 bank2_14 = true := by decide +kernel
theorem h2_14_1 : reTest 2 8 tile14 bank2_14 = true := by decide +kernel
theorem h2_14_2 : imTest 2 8 tile14 bank2_14 = true := by decide +kernel
theorem h2_14_3 : freqTest 7 tile14 bank2_14 = true := by decide +kernel
theorem h2_14_4 : sinTest 2 7 tile14 bank2_14 = true := by decide +kernel
theorem h2_14_5 : modeTest 2 7 tile14 bank2_14 0 = true := by decide +kernel
theorem h2_14_6 : modeTest 2 7 tile14 bank2_14 1 = true := by decide +kernel
theorem h2_14_7 : modeTest 2 7 tile14 bank2_14 2 = true := by decide +kernel
theorem h2_14_8 : modeTest 2 7 tile14 bank2_14 3 = true := by decide +kernel
theorem h2_14_9 : modeTest 2 7 tile14 bank2_14 4 = true := by decide +kernel
theorem h2_14_10 : modeTest 2 7 tile14 bank2_14 5 = true := by decide +kernel
theorem h2_14_11 : modeTest 2 7 tile14 bank2_14 6 = true := by decide +kernel
theorem h2_14_12 : modeTest 2 7 tile14 bank2_14 7 = true := by decide +kernel
theorem h2_14_13 : modeTest 2 7 tile14 bank2_14 8 = true := by decide +kernel
theorem h2_14_14 : modeTest 2 7 tile14 bank2_14 9 = true := by decide +kernel

theorem valid2_14 : Valid 2 7 8 7 tile14 bank2_14 := by
  refine ⟨h2_14_0,h2_14_1,h2_14_2,h2_14_3,h2_14_4,?_,verify2_14⟩
  intro n hn
  interval_cases n
  · exact h2_14_5
  · exact h2_14_6
  · exact h2_14_7
  · exact h2_14_8
  · exact h2_14_9
  · exact h2_14_10
  · exact h2_14_11
  · exact h2_14_12
  · exact h2_14_13
  · exact h2_14_14

theorem h2_15_0 : tableTest 2 7 tile15 bank2_15 = true := by decide +kernel
theorem h2_15_1 : reTest 2 8 tile15 bank2_15 = true := by decide +kernel
theorem h2_15_2 : imTest 2 8 tile15 bank2_15 = true := by decide +kernel
theorem h2_15_3 : freqTest 8 tile15 bank2_15 = true := by decide +kernel
theorem h2_15_4 : sinTest 2 8 tile15 bank2_15 = true := by decide +kernel
theorem h2_15_5 : modeTest 2 8 tile15 bank2_15 0 = true := by decide +kernel
theorem h2_15_6 : modeTest 2 8 tile15 bank2_15 1 = true := by decide +kernel
theorem h2_15_7 : modeTest 2 8 tile15 bank2_15 2 = true := by decide +kernel
theorem h2_15_8 : modeTest 2 8 tile15 bank2_15 3 = true := by decide +kernel
theorem h2_15_9 : modeTest 2 8 tile15 bank2_15 4 = true := by decide +kernel
theorem h2_15_10 : modeTest 2 8 tile15 bank2_15 5 = true := by decide +kernel
theorem h2_15_11 : modeTest 2 8 tile15 bank2_15 6 = true := by decide +kernel
theorem h2_15_12 : modeTest 2 8 tile15 bank2_15 7 = true := by decide +kernel
theorem h2_15_13 : modeTest 2 8 tile15 bank2_15 8 = true := by decide +kernel
theorem h2_15_14 : modeTest 2 8 tile15 bank2_15 9 = true := by decide +kernel

theorem valid2_15 : Valid 2 7 8 8 tile15 bank2_15 := by
  refine ⟨h2_15_0,h2_15_1,h2_15_2,h2_15_3,h2_15_4,?_,verify2_15⟩
  intro n hn
  interval_cases n
  · exact h2_15_5
  · exact h2_15_6
  · exact h2_15_7
  · exact h2_15_8
  · exact h2_15_9
  · exact h2_15_10
  · exact h2_15_11
  · exact h2_15_12
  · exact h2_15_13
  · exact h2_15_14

theorem h2_16_0 : tableTest 2 8 tile16 bank2_16 = true := by decide +kernel
theorem h2_16_1 : reTest 2 8 tile16 bank2_16 = true := by decide +kernel
theorem h2_16_2 : imTest 2 8 tile16 bank2_16 = true := by decide +kernel
theorem h2_16_3 : freqTest 8 tile16 bank2_16 = true := by decide +kernel
theorem h2_16_4 : sinTest 2 8 tile16 bank2_16 = true := by decide +kernel
theorem h2_16_5 : modeTest 2 8 tile16 bank2_16 0 = true := by decide +kernel
theorem h2_16_6 : modeTest 2 8 tile16 bank2_16 1 = true := by decide +kernel
theorem h2_16_7 : modeTest 2 8 tile16 bank2_16 2 = true := by decide +kernel
theorem h2_16_8 : modeTest 2 8 tile16 bank2_16 3 = true := by decide +kernel
theorem h2_16_9 : modeTest 2 8 tile16 bank2_16 4 = true := by decide +kernel
theorem h2_16_10 : modeTest 2 8 tile16 bank2_16 5 = true := by decide +kernel
theorem h2_16_11 : modeTest 2 8 tile16 bank2_16 6 = true := by decide +kernel
theorem h2_16_12 : modeTest 2 8 tile16 bank2_16 7 = true := by decide +kernel
theorem h2_16_13 : modeTest 2 8 tile16 bank2_16 8 = true := by decide +kernel
theorem h2_16_14 : modeTest 2 8 tile16 bank2_16 9 = true := by decide +kernel

theorem valid2_16 : Valid 2 8 8 8 tile16 bank2_16 := by
  refine ⟨h2_16_0,h2_16_1,h2_16_2,h2_16_3,h2_16_4,?_,verify2_16⟩
  intro n hn
  interval_cases n
  · exact h2_16_5
  · exact h2_16_6
  · exact h2_16_7
  · exact h2_16_8
  · exact h2_16_9
  · exact h2_16_10
  · exact h2_16_11
  · exact h2_16_12
  · exact h2_16_13
  · exact h2_16_14

theorem h2_17_0 : tableTest 2 8 tile17 bank2_17 = true := by decide +kernel
theorem h2_17_1 : reTest 2 9 tile17 bank2_17 = true := by decide +kernel
theorem h2_17_2 : imTest 2 9 tile17 bank2_17 = true := by decide +kernel
theorem h2_17_3 : freqTest 8 tile17 bank2_17 = true := by decide +kernel
theorem h2_17_4 : sinTest 2 8 tile17 bank2_17 = true := by decide +kernel
theorem h2_17_5 : modeTest 2 8 tile17 bank2_17 0 = true := by decide +kernel
theorem h2_17_6 : modeTest 2 8 tile17 bank2_17 1 = true := by decide +kernel
theorem h2_17_7 : modeTest 2 8 tile17 bank2_17 2 = true := by decide +kernel
theorem h2_17_8 : modeTest 2 8 tile17 bank2_17 3 = true := by decide +kernel
theorem h2_17_9 : modeTest 2 8 tile17 bank2_17 4 = true := by decide +kernel
theorem h2_17_10 : modeTest 2 8 tile17 bank2_17 5 = true := by decide +kernel
theorem h2_17_11 : modeTest 2 8 tile17 bank2_17 6 = true := by decide +kernel
theorem h2_17_12 : modeTest 2 8 tile17 bank2_17 7 = true := by decide +kernel
theorem h2_17_13 : modeTest 2 8 tile17 bank2_17 8 = true := by decide +kernel
theorem h2_17_14 : modeTest 2 8 tile17 bank2_17 9 = true := by decide +kernel

theorem valid2_17 : Valid 2 8 9 8 tile17 bank2_17 := by
  refine ⟨h2_17_0,h2_17_1,h2_17_2,h2_17_3,h2_17_4,?_,verify2_17⟩
  intro n hn
  interval_cases n
  · exact h2_17_5
  · exact h2_17_6
  · exact h2_17_7
  · exact h2_17_8
  · exact h2_17_9
  · exact h2_17_10
  · exact h2_17_11
  · exact h2_17_12
  · exact h2_17_13
  · exact h2_17_14

theorem h2_18_0 : tableTest 2 8 tile18 bank2_18 = true := by decide +kernel
theorem h2_18_1 : reTest 2 9 tile18 bank2_18 = true := by decide +kernel
theorem h2_18_2 : imTest 2 9 tile18 bank2_18 = true := by decide +kernel
theorem h2_18_3 : freqTest 9 tile18 bank2_18 = true := by decide +kernel
theorem h2_18_4 : sinTest 2 9 tile18 bank2_18 = true := by decide +kernel
theorem h2_18_5 : modeTest 2 9 tile18 bank2_18 0 = true := by decide +kernel
theorem h2_18_6 : modeTest 2 9 tile18 bank2_18 1 = true := by decide +kernel
theorem h2_18_7 : modeTest 2 9 tile18 bank2_18 2 = true := by decide +kernel
theorem h2_18_8 : modeTest 2 9 tile18 bank2_18 3 = true := by decide +kernel
theorem h2_18_9 : modeTest 2 9 tile18 bank2_18 4 = true := by decide +kernel
theorem h2_18_10 : modeTest 2 9 tile18 bank2_18 5 = true := by decide +kernel
theorem h2_18_11 : modeTest 2 9 tile18 bank2_18 6 = true := by decide +kernel
theorem h2_18_12 : modeTest 2 9 tile18 bank2_18 7 = true := by decide +kernel
theorem h2_18_13 : modeTest 2 9 tile18 bank2_18 8 = true := by decide +kernel
theorem h2_18_14 : modeTest 2 9 tile18 bank2_18 9 = true := by decide +kernel

theorem valid2_18 : Valid 2 8 9 9 tile18 bank2_18 := by
  refine ⟨h2_18_0,h2_18_1,h2_18_2,h2_18_3,h2_18_4,?_,verify2_18⟩
  intro n hn
  interval_cases n
  · exact h2_18_5
  · exact h2_18_6
  · exact h2_18_7
  · exact h2_18_8
  · exact h2_18_9
  · exact h2_18_10
  · exact h2_18_11
  · exact h2_18_12
  · exact h2_18_13
  · exact h2_18_14

theorem h2_19_0 : tableTest 2 9 tile19 bank2_19 = true := by decide +kernel
theorem h2_19_1 : reTest 2 9 tile19 bank2_19 = true := by decide +kernel
theorem h2_19_2 : imTest 2 9 tile19 bank2_19 = true := by decide +kernel
theorem h2_19_3 : freqTest 9 tile19 bank2_19 = true := by decide +kernel
theorem h2_19_4 : sinTest 2 9 tile19 bank2_19 = true := by decide +kernel
theorem h2_19_5 : modeTest 2 9 tile19 bank2_19 0 = true := by decide +kernel
theorem h2_19_6 : modeTest 2 9 tile19 bank2_19 1 = true := by decide +kernel
theorem h2_19_7 : modeTest 2 9 tile19 bank2_19 2 = true := by decide +kernel
theorem h2_19_8 : modeTest 2 9 tile19 bank2_19 3 = true := by decide +kernel
theorem h2_19_9 : modeTest 2 9 tile19 bank2_19 4 = true := by decide +kernel
theorem h2_19_10 : modeTest 2 9 tile19 bank2_19 5 = true := by decide +kernel
theorem h2_19_11 : modeTest 2 9 tile19 bank2_19 6 = true := by decide +kernel
theorem h2_19_12 : modeTest 2 9 tile19 bank2_19 7 = true := by decide +kernel
theorem h2_19_13 : modeTest 2 9 tile19 bank2_19 8 = true := by decide +kernel
theorem h2_19_14 : modeTest 2 9 tile19 bank2_19 9 = true := by decide +kernel

theorem valid2_19 : Valid 2 9 9 9 tile19 bank2_19 := by
  refine ⟨h2_19_0,h2_19_1,h2_19_2,h2_19_3,h2_19_4,?_,verify2_19⟩
  intro n hn
  interval_cases n
  · exact h2_19_5
  · exact h2_19_6
  · exact h2_19_7
  · exact h2_19_8
  · exact h2_19_9
  · exact h2_19_10
  · exact h2_19_11
  · exact h2_19_12
  · exact h2_19_13
  · exact h2_19_14

end VortexM2.Orchid
