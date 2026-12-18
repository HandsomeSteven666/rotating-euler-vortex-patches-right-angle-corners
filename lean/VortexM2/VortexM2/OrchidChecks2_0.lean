import VortexM2.OrchidTiles
import VortexM2.OrchidData2

namespace VortexM2.Orchid

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
set_option Elab.async false

theorem h2_0_0 : tableTest 2 3 tile0 bank2_0 = true := by decide +kernel
theorem h2_0_1 : reTest 2 5 tile0 bank2_0 = true := by decide +kernel
theorem h2_0_2 : imTest 2 5 tile0 bank2_0 = true := by decide +kernel
theorem h2_0_3 : freqTest 0 tile0 bank2_0 = true := by decide +kernel
theorem h2_0_4 : sinTest 2 0 tile0 bank2_0 = true := by decide +kernel
theorem h2_0_5 : modeTest 2 0 tile0 bank2_0 0 = true := by decide +kernel
theorem h2_0_6 : modeTest 2 0 tile0 bank2_0 1 = true := by decide +kernel
theorem h2_0_7 : modeTest 2 0 tile0 bank2_0 2 = true := by decide +kernel
theorem h2_0_8 : modeTest 2 0 tile0 bank2_0 3 = true := by decide +kernel
theorem h2_0_9 : modeTest 2 0 tile0 bank2_0 4 = true := by decide +kernel
theorem h2_0_10 : modeTest 2 0 tile0 bank2_0 5 = true := by decide +kernel
theorem h2_0_11 : modeTest 2 0 tile0 bank2_0 6 = true := by decide +kernel
theorem h2_0_12 : modeTest 2 0 tile0 bank2_0 7 = true := by decide +kernel
theorem h2_0_13 : modeTest 2 0 tile0 bank2_0 8 = true := by decide +kernel
theorem h2_0_14 : modeTest 2 0 tile0 bank2_0 9 = true := by decide +kernel

theorem valid2_0 : Valid 2 3 5 0 tile0 bank2_0 := by
  refine ⟨h2_0_0,h2_0_1,h2_0_2,h2_0_3,h2_0_4,?_,verify2_0⟩
  intro n hn
  interval_cases n
  · exact h2_0_5
  · exact h2_0_6
  · exact h2_0_7
  · exact h2_0_8
  · exact h2_0_9
  · exact h2_0_10
  · exact h2_0_11
  · exact h2_0_12
  · exact h2_0_13
  · exact h2_0_14

theorem h2_1_0 : tableTest 2 3 tile1 bank2_1 = true := by decide +kernel
theorem h2_1_1 : reTest 2 5 tile1 bank2_1 = true := by decide +kernel
theorem h2_1_2 : imTest 2 5 tile1 bank2_1 = true := by decide +kernel
theorem h2_1_3 : freqTest 1 tile1 bank2_1 = true := by decide +kernel
theorem h2_1_4 : sinTest 2 1 tile1 bank2_1 = true := by decide +kernel
theorem h2_1_5 : modeTest 2 1 tile1 bank2_1 0 = true := by decide +kernel
theorem h2_1_6 : modeTest 2 1 tile1 bank2_1 1 = true := by decide +kernel
theorem h2_1_7 : modeTest 2 1 tile1 bank2_1 2 = true := by decide +kernel
theorem h2_1_8 : modeTest 2 1 tile1 bank2_1 3 = true := by decide +kernel
theorem h2_1_9 : modeTest 2 1 tile1 bank2_1 4 = true := by decide +kernel
theorem h2_1_10 : modeTest 2 1 tile1 bank2_1 5 = true := by decide +kernel
theorem h2_1_11 : modeTest 2 1 tile1 bank2_1 6 = true := by decide +kernel
theorem h2_1_12 : modeTest 2 1 tile1 bank2_1 7 = true := by decide +kernel
theorem h2_1_13 : modeTest 2 1 tile1 bank2_1 8 = true := by decide +kernel
theorem h2_1_14 : modeTest 2 1 tile1 bank2_1 9 = true := by decide +kernel

theorem valid2_1 : Valid 2 3 5 1 tile1 bank2_1 := by
  refine ⟨h2_1_0,h2_1_1,h2_1_2,h2_1_3,h2_1_4,?_,verify2_1⟩
  intro n hn
  interval_cases n
  · exact h2_1_5
  · exact h2_1_6
  · exact h2_1_7
  · exact h2_1_8
  · exact h2_1_9
  · exact h2_1_10
  · exact h2_1_11
  · exact h2_1_12
  · exact h2_1_13
  · exact h2_1_14

theorem h2_2_0 : tableTest 2 4 tile2 bank2_2 = true := by decide +kernel
theorem h2_2_1 : reTest 2 5 tile2 bank2_2 = true := by decide +kernel
theorem h2_2_2 : imTest 2 5 tile2 bank2_2 = true := by decide +kernel
theorem h2_2_3 : freqTest 1 tile2 bank2_2 = true := by decide +kernel
theorem h2_2_4 : sinTest 2 1 tile2 bank2_2 = true := by decide +kernel
theorem h2_2_5 : modeTest 2 1 tile2 bank2_2 0 = true := by decide +kernel
theorem h2_2_6 : modeTest 2 1 tile2 bank2_2 1 = true := by decide +kernel
theorem h2_2_7 : modeTest 2 1 tile2 bank2_2 2 = true := by decide +kernel
theorem h2_2_8 : modeTest 2 1 tile2 bank2_2 3 = true := by decide +kernel
theorem h2_2_9 : modeTest 2 1 tile2 bank2_2 4 = true := by decide +kernel
theorem h2_2_10 : modeTest 2 1 tile2 bank2_2 5 = true := by decide +kernel
theorem h2_2_11 : modeTest 2 1 tile2 bank2_2 6 = true := by decide +kernel
theorem h2_2_12 : modeTest 2 1 tile2 bank2_2 7 = true := by decide +kernel
theorem h2_2_13 : modeTest 2 1 tile2 bank2_2 8 = true := by decide +kernel
theorem h2_2_14 : modeTest 2 1 tile2 bank2_2 9 = true := by decide +kernel

theorem valid2_2 : Valid 2 4 5 1 tile2 bank2_2 := by
  refine ⟨h2_2_0,h2_2_1,h2_2_2,h2_2_3,h2_2_4,?_,verify2_2⟩
  intro n hn
  interval_cases n
  · exact h2_2_5
  · exact h2_2_6
  · exact h2_2_7
  · exact h2_2_8
  · exact h2_2_9
  · exact h2_2_10
  · exact h2_2_11
  · exact h2_2_12
  · exact h2_2_13
  · exact h2_2_14

theorem h2_3_0 : tableTest 2 4 tile3 bank2_3 = true := by decide +kernel
theorem h2_3_1 : reTest 2 5 tile3 bank2_3 = true := by decide +kernel
theorem h2_3_2 : imTest 2 5 tile3 bank2_3 = true := by decide +kernel
theorem h2_3_3 : freqTest 2 tile3 bank2_3 = true := by decide +kernel
theorem h2_3_4 : sinTest 2 2 tile3 bank2_3 = true := by decide +kernel
theorem h2_3_5 : modeTest 2 2 tile3 bank2_3 0 = true := by decide +kernel
theorem h2_3_6 : modeTest 2 2 tile3 bank2_3 1 = true := by decide +kernel
theorem h2_3_7 : modeTest 2 2 tile3 bank2_3 2 = true := by decide +kernel
theorem h2_3_8 : modeTest 2 2 tile3 bank2_3 3 = true := by decide +kernel
theorem h2_3_9 : modeTest 2 2 tile3 bank2_3 4 = true := by decide +kernel
theorem h2_3_10 : modeTest 2 2 tile3 bank2_3 5 = true := by decide +kernel
theorem h2_3_11 : modeTest 2 2 tile3 bank2_3 6 = true := by decide +kernel
theorem h2_3_12 : modeTest 2 2 tile3 bank2_3 7 = true := by decide +kernel
theorem h2_3_13 : modeTest 2 2 tile3 bank2_3 8 = true := by decide +kernel
theorem h2_3_14 : modeTest 2 2 tile3 bank2_3 9 = true := by decide +kernel

theorem valid2_3 : Valid 2 4 5 2 tile3 bank2_3 := by
  refine ⟨h2_3_0,h2_3_1,h2_3_2,h2_3_3,h2_3_4,?_,verify2_3⟩
  intro n hn
  interval_cases n
  · exact h2_3_5
  · exact h2_3_6
  · exact h2_3_7
  · exact h2_3_8
  · exact h2_3_9
  · exact h2_3_10
  · exact h2_3_11
  · exact h2_3_12
  · exact h2_3_13
  · exact h2_3_14

theorem h2_4_0 : tableTest 2 4 tile4 bank2_4 = true := by decide +kernel
theorem h2_4_1 : reTest 2 5 tile4 bank2_4 = true := by decide +kernel
theorem h2_4_2 : imTest 2 5 tile4 bank2_4 = true := by decide +kernel
theorem h2_4_3 : freqTest 3 tile4 bank2_4 = true := by decide +kernel
theorem h2_4_4 : sinTest 2 3 tile4 bank2_4 = true := by decide +kernel
theorem h2_4_5 : modeTest 2 3 tile4 bank2_4 0 = true := by decide +kernel
theorem h2_4_6 : modeTest 2 3 tile4 bank2_4 1 = true := by decide +kernel
theorem h2_4_7 : modeTest 2 3 tile4 bank2_4 2 = true := by decide +kernel
theorem h2_4_8 : modeTest 2 3 tile4 bank2_4 3 = true := by decide +kernel
theorem h2_4_9 : modeTest 2 3 tile4 bank2_4 4 = true := by decide +kernel
theorem h2_4_10 : modeTest 2 3 tile4 bank2_4 5 = true := by decide +kernel
theorem h2_4_11 : modeTest 2 3 tile4 bank2_4 6 = true := by decide +kernel
theorem h2_4_12 : modeTest 2 3 tile4 bank2_4 7 = true := by decide +kernel
theorem h2_4_13 : modeTest 2 3 tile4 bank2_4 8 = true := by decide +kernel
theorem h2_4_14 : modeTest 2 3 tile4 bank2_4 9 = true := by decide +kernel

theorem valid2_4 : Valid 2 4 5 3 tile4 bank2_4 := by
  refine ⟨h2_4_0,h2_4_1,h2_4_2,h2_4_3,h2_4_4,?_,verify2_4⟩
  intro n hn
  interval_cases n
  · exact h2_4_5
  · exact h2_4_6
  · exact h2_4_7
  · exact h2_4_8
  · exact h2_4_9
  · exact h2_4_10
  · exact h2_4_11
  · exact h2_4_12
  · exact h2_4_13
  · exact h2_4_14

theorem h2_5_0 : tableTest 2 5 tile5 bank2_5 = true := by decide +kernel
theorem h2_5_1 : reTest 2 5 tile5 bank2_5 = true := by decide +kernel
theorem h2_5_2 : imTest 2 5 tile5 bank2_5 = true := by decide +kernel
theorem h2_5_3 : freqTest 3 tile5 bank2_5 = true := by decide +kernel
theorem h2_5_4 : sinTest 2 3 tile5 bank2_5 = true := by decide +kernel
theorem h2_5_5 : modeTest 2 3 tile5 bank2_5 0 = true := by decide +kernel
theorem h2_5_6 : modeTest 2 3 tile5 bank2_5 1 = true := by decide +kernel
theorem h2_5_7 : modeTest 2 3 tile5 bank2_5 2 = true := by decide +kernel
theorem h2_5_8 : modeTest 2 3 tile5 bank2_5 3 = true := by decide +kernel
theorem h2_5_9 : modeTest 2 3 tile5 bank2_5 4 = true := by decide +kernel
theorem h2_5_10 : modeTest 2 3 tile5 bank2_5 5 = true := by decide +kernel
theorem h2_5_11 : modeTest 2 3 tile5 bank2_5 6 = true := by decide +kernel
theorem h2_5_12 : modeTest 2 3 tile5 bank2_5 7 = true := by decide +kernel
theorem h2_5_13 : modeTest 2 3 tile5 bank2_5 8 = true := by decide +kernel
theorem h2_5_14 : modeTest 2 3 tile5 bank2_5 9 = true := by decide +kernel

theorem valid2_5 : Valid 2 5 5 3 tile5 bank2_5 := by
  refine ⟨h2_5_0,h2_5_1,h2_5_2,h2_5_3,h2_5_4,?_,verify2_5⟩
  intro n hn
  interval_cases n
  · exact h2_5_5
  · exact h2_5_6
  · exact h2_5_7
  · exact h2_5_8
  · exact h2_5_9
  · exact h2_5_10
  · exact h2_5_11
  · exact h2_5_12
  · exact h2_5_13
  · exact h2_5_14

theorem h2_6_0 : tableTest 2 5 tile6 bank2_6 = true := by decide +kernel
theorem h2_6_1 : reTest 2 5 tile6 bank2_6 = true := by decide +kernel
theorem h2_6_2 : imTest 2 5 tile6 bank2_6 = true := by decide +kernel
theorem h2_6_3 : freqTest 4 tile6 bank2_6 = true := by decide +kernel
theorem h2_6_4 : sinTest 2 4 tile6 bank2_6 = true := by decide +kernel
theorem h2_6_5 : modeTest 2 4 tile6 bank2_6 0 = true := by decide +kernel
theorem h2_6_6 : modeTest 2 4 tile6 bank2_6 1 = true := by decide +kernel
theorem h2_6_7 : modeTest 2 4 tile6 bank2_6 2 = true := by decide +kernel
theorem h2_6_8 : modeTest 2 4 tile6 bank2_6 3 = true := by decide +kernel
theorem h2_6_9 : modeTest 2 4 tile6 bank2_6 4 = true := by decide +kernel
theorem h2_6_10 : modeTest 2 4 tile6 bank2_6 5 = true := by decide +kernel
theorem h2_6_11 : modeTest 2 4 tile6 bank2_6 6 = true := by decide +kernel
theorem h2_6_12 : modeTest 2 4 tile6 bank2_6 7 = true := by decide +kernel
theorem h2_6_13 : modeTest 2 4 tile6 bank2_6 8 = true := by decide +kernel
theorem h2_6_14 : modeTest 2 4 tile6 bank2_6 9 = true := by decide +kernel

theorem valid2_6 : Valid 2 5 5 4 tile6 bank2_6 := by
  refine ⟨h2_6_0,h2_6_1,h2_6_2,h2_6_3,h2_6_4,?_,verify2_6⟩
  intro n hn
  interval_cases n
  · exact h2_6_5
  · exact h2_6_6
  · exact h2_6_7
  · exact h2_6_8
  · exact h2_6_9
  · exact h2_6_10
  · exact h2_6_11
  · exact h2_6_12
  · exact h2_6_13
  · exact h2_6_14

theorem h2_7_0 : tableTest 2 5 tile7 bank2_7 = true := by decide +kernel
theorem h2_7_1 : reTest 2 6 tile7 bank2_7 = true := by decide +kernel
theorem h2_7_2 : imTest 2 6 tile7 bank2_7 = true := by decide +kernel
theorem h2_7_3 : freqTest 4 tile7 bank2_7 = true := by decide +kernel
theorem h2_7_4 : sinTest 2 4 tile7 bank2_7 = true := by decide +kernel
theorem h2_7_5 : modeTest 2 4 tile7 bank2_7 0 = true := by decide +kernel
theorem h2_7_6 : modeTest 2 4 tile7 bank2_7 1 = true := by decide +kernel
theorem h2_7_7 : modeTest 2 4 tile7 bank2_7 2 = true := by decide +kernel
theorem h2_7_8 : modeTest 2 4 tile7 bank2_7 3 = true := by decide +kernel
theorem h2_7_9 : modeTest 2 4 tile7 bank2_7 4 = true := by decide +kernel
theorem h2_7_10 : modeTest 2 4 tile7 bank2_7 5 = true := by decide +kernel
theorem h2_7_11 : modeTest 2 4 tile7 bank2_7 6 = true := by decide +kernel
theorem h2_7_12 : modeTest 2 4 tile7 bank2_7 7 = true := by decide +kernel
theorem h2_7_13 : modeTest 2 4 tile7 bank2_7 8 = true := by decide +kernel
theorem h2_7_14 : modeTest 2 4 tile7 bank2_7 9 = true := by decide +kernel

theorem valid2_7 : Valid 2 5 6 4 tile7 bank2_7 := by
  refine ⟨h2_7_0,h2_7_1,h2_7_2,h2_7_3,h2_7_4,?_,verify2_7⟩
  intro n hn
  interval_cases n
  · exact h2_7_5
  · exact h2_7_6
  · exact h2_7_7
  · exact h2_7_8
  · exact h2_7_9
  · exact h2_7_10
  · exact h2_7_11
  · exact h2_7_12
  · exact h2_7_13
  · exact h2_7_14

theorem h2_8_0 : tableTest 2 5 tile8 bank2_8 = true := by decide +kernel
theorem h2_8_1 : reTest 2 6 tile8 bank2_8 = true := by decide +kernel
theorem h2_8_2 : imTest 2 6 tile8 bank2_8 = true := by decide +kernel
theorem h2_8_3 : freqTest 5 tile8 bank2_8 = true := by decide +kernel
theorem h2_8_4 : sinTest 2 5 tile8 bank2_8 = true := by decide +kernel
theorem h2_8_5 : modeTest 2 5 tile8 bank2_8 0 = true := by decide +kernel
theorem h2_8_6 : modeTest 2 5 tile8 bank2_8 1 = true := by decide +kernel
theorem h2_8_7 : modeTest 2 5 tile8 bank2_8 2 = true := by decide +kernel
theorem h2_8_8 : modeTest 2 5 tile8 bank2_8 3 = true := by decide +kernel
theorem h2_8_9 : modeTest 2 5 tile8 bank2_8 4 = true := by decide +kernel
theorem h2_8_10 : modeTest 2 5 tile8 bank2_8 5 = true := by decide +kernel
theorem h2_8_11 : modeTest 2 5 tile8 bank2_8 6 = true := by decide +kernel
theorem h2_8_12 : modeTest 2 5 tile8 bank2_8 7 = true := by decide +kernel
theorem h2_8_13 : modeTest 2 5 tile8 bank2_8 8 = true := by decide +kernel
theorem h2_8_14 : modeTest 2 5 tile8 bank2_8 9 = true := by decide +kernel

theorem valid2_8 : Valid 2 5 6 5 tile8 bank2_8 := by
  refine ⟨h2_8_0,h2_8_1,h2_8_2,h2_8_3,h2_8_4,?_,verify2_8⟩
  intro n hn
  interval_cases n
  · exact h2_8_5
  · exact h2_8_6
  · exact h2_8_7
  · exact h2_8_8
  · exact h2_8_9
  · exact h2_8_10
  · exact h2_8_11
  · exact h2_8_12
  · exact h2_8_13
  · exact h2_8_14

theorem h2_9_0 : tableTest 2 6 tile9 bank2_9 = true := by decide +kernel
theorem h2_9_1 : reTest 2 6 tile9 bank2_9 = true := by decide +kernel
theorem h2_9_2 : imTest 2 6 tile9 bank2_9 = true := by decide +kernel
theorem h2_9_3 : freqTest 5 tile9 bank2_9 = true := by decide +kernel
theorem h2_9_4 : sinTest 2 5 tile9 bank2_9 = true := by decide +kernel
theorem h2_9_5 : modeTest 2 5 tile9 bank2_9 0 = true := by decide +kernel
theorem h2_9_6 : modeTest 2 5 tile9 bank2_9 1 = true := by decide +kernel
theorem h2_9_7 : modeTest 2 5 tile9 bank2_9 2 = true := by decide +kernel
theorem h2_9_8 : modeTest 2 5 tile9 bank2_9 3 = true := by decide +kernel
theorem h2_9_9 : modeTest 2 5 tile9 bank2_9 4 = true := by decide +kernel
theorem h2_9_10 : modeTest 2 5 tile9 bank2_9 5 = true := by decide +kernel
theorem h2_9_11 : modeTest 2 5 tile9 bank2_9 6 = true := by decide +kernel
theorem h2_9_12 : modeTest 2 5 tile9 bank2_9 7 = true := by decide +kernel
theorem h2_9_13 : modeTest 2 5 tile9 bank2_9 8 = true := by decide +kernel
theorem h2_9_14 : modeTest 2 5 tile9 bank2_9 9 = true := by decide +kernel

theorem valid2_9 : Valid 2 6 6 5 tile9 bank2_9 := by
  refine ⟨h2_9_0,h2_9_1,h2_9_2,h2_9_3,h2_9_4,?_,verify2_9⟩
  intro n hn
  interval_cases n
  · exact h2_9_5
  · exact h2_9_6
  · exact h2_9_7
  · exact h2_9_8
  · exact h2_9_9
  · exact h2_9_10
  · exact h2_9_11
  · exact h2_9_12
  · exact h2_9_13
  · exact h2_9_14

end VortexM2.Orchid
