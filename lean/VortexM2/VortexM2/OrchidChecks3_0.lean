import VortexM2.OrchidTiles
import VortexM2.OrchidData3

namespace VortexM2.Orchid

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
set_option Elab.async false

theorem h3_0_0 : tableTest 3 3 tile0 bank3_0 = true := by decide +kernel
theorem h3_0_1 : reTest 3 5 tile0 bank3_0 = true := by decide +kernel
theorem h3_0_2 : imTest 3 5 tile0 bank3_0 = true := by decide +kernel
theorem h3_0_3 : freqTest 0 tile0 bank3_0 = true := by decide +kernel
theorem h3_0_4 : sinTest 3 0 tile0 bank3_0 = true := by decide +kernel
theorem h3_0_5 : modeTest 3 0 tile0 bank3_0 0 = true := by decide +kernel
theorem h3_0_6 : modeTest 3 0 tile0 bank3_0 1 = true := by decide +kernel
theorem h3_0_7 : modeTest 3 0 tile0 bank3_0 2 = true := by decide +kernel
theorem h3_0_8 : modeTest 3 0 tile0 bank3_0 3 = true := by decide +kernel
theorem h3_0_9 : modeTest 3 0 tile0 bank3_0 4 = true := by decide +kernel
theorem h3_0_10 : modeTest 3 0 tile0 bank3_0 5 = true := by decide +kernel
theorem h3_0_11 : modeTest 3 0 tile0 bank3_0 6 = true := by decide +kernel
theorem h3_0_12 : modeTest 3 0 tile0 bank3_0 7 = true := by decide +kernel
theorem h3_0_13 : modeTest 3 0 tile0 bank3_0 8 = true := by decide +kernel
theorem h3_0_14 : modeTest 3 0 tile0 bank3_0 9 = true := by decide +kernel

theorem valid3_0 : Valid 3 3 5 0 tile0 bank3_0 := by
  refine ⟨h3_0_0,h3_0_1,h3_0_2,h3_0_3,h3_0_4,?_,verify3_0⟩
  intro n hn
  interval_cases n
  · exact h3_0_5
  · exact h3_0_6
  · exact h3_0_7
  · exact h3_0_8
  · exact h3_0_9
  · exact h3_0_10
  · exact h3_0_11
  · exact h3_0_12
  · exact h3_0_13
  · exact h3_0_14

theorem h3_1_0 : tableTest 3 3 tile1 bank3_1 = true := by decide +kernel
theorem h3_1_1 : reTest 3 5 tile1 bank3_1 = true := by decide +kernel
theorem h3_1_2 : imTest 3 5 tile1 bank3_1 = true := by decide +kernel
theorem h3_1_3 : freqTest 1 tile1 bank3_1 = true := by decide +kernel
theorem h3_1_4 : sinTest 3 1 tile1 bank3_1 = true := by decide +kernel
theorem h3_1_5 : modeTest 3 1 tile1 bank3_1 0 = true := by decide +kernel
theorem h3_1_6 : modeTest 3 1 tile1 bank3_1 1 = true := by decide +kernel
theorem h3_1_7 : modeTest 3 1 tile1 bank3_1 2 = true := by decide +kernel
theorem h3_1_8 : modeTest 3 1 tile1 bank3_1 3 = true := by decide +kernel
theorem h3_1_9 : modeTest 3 1 tile1 bank3_1 4 = true := by decide +kernel
theorem h3_1_10 : modeTest 3 1 tile1 bank3_1 5 = true := by decide +kernel
theorem h3_1_11 : modeTest 3 1 tile1 bank3_1 6 = true := by decide +kernel
theorem h3_1_12 : modeTest 3 1 tile1 bank3_1 7 = true := by decide +kernel
theorem h3_1_13 : modeTest 3 1 tile1 bank3_1 8 = true := by decide +kernel
theorem h3_1_14 : modeTest 3 1 tile1 bank3_1 9 = true := by decide +kernel

theorem valid3_1 : Valid 3 3 5 1 tile1 bank3_1 := by
  refine ⟨h3_1_0,h3_1_1,h3_1_2,h3_1_3,h3_1_4,?_,verify3_1⟩
  intro n hn
  interval_cases n
  · exact h3_1_5
  · exact h3_1_6
  · exact h3_1_7
  · exact h3_1_8
  · exact h3_1_9
  · exact h3_1_10
  · exact h3_1_11
  · exact h3_1_12
  · exact h3_1_13
  · exact h3_1_14

theorem h3_2_0 : tableTest 3 4 tile2 bank3_2 = true := by decide +kernel
theorem h3_2_1 : reTest 3 5 tile2 bank3_2 = true := by decide +kernel
theorem h3_2_2 : imTest 3 5 tile2 bank3_2 = true := by decide +kernel
theorem h3_2_3 : freqTest 1 tile2 bank3_2 = true := by decide +kernel
theorem h3_2_4 : sinTest 3 1 tile2 bank3_2 = true := by decide +kernel
theorem h3_2_5 : modeTest 3 1 tile2 bank3_2 0 = true := by decide +kernel
theorem h3_2_6 : modeTest 3 1 tile2 bank3_2 1 = true := by decide +kernel
theorem h3_2_7 : modeTest 3 1 tile2 bank3_2 2 = true := by decide +kernel
theorem h3_2_8 : modeTest 3 1 tile2 bank3_2 3 = true := by decide +kernel
theorem h3_2_9 : modeTest 3 1 tile2 bank3_2 4 = true := by decide +kernel
theorem h3_2_10 : modeTest 3 1 tile2 bank3_2 5 = true := by decide +kernel
theorem h3_2_11 : modeTest 3 1 tile2 bank3_2 6 = true := by decide +kernel
theorem h3_2_12 : modeTest 3 1 tile2 bank3_2 7 = true := by decide +kernel
theorem h3_2_13 : modeTest 3 1 tile2 bank3_2 8 = true := by decide +kernel
theorem h3_2_14 : modeTest 3 1 tile2 bank3_2 9 = true := by decide +kernel

theorem valid3_2 : Valid 3 4 5 1 tile2 bank3_2 := by
  refine ⟨h3_2_0,h3_2_1,h3_2_2,h3_2_3,h3_2_4,?_,verify3_2⟩
  intro n hn
  interval_cases n
  · exact h3_2_5
  · exact h3_2_6
  · exact h3_2_7
  · exact h3_2_8
  · exact h3_2_9
  · exact h3_2_10
  · exact h3_2_11
  · exact h3_2_12
  · exact h3_2_13
  · exact h3_2_14

theorem h3_3_0 : tableTest 3 4 tile3 bank3_3 = true := by decide +kernel
theorem h3_3_1 : reTest 3 5 tile3 bank3_3 = true := by decide +kernel
theorem h3_3_2 : imTest 3 5 tile3 bank3_3 = true := by decide +kernel
theorem h3_3_3 : freqTest 2 tile3 bank3_3 = true := by decide +kernel
theorem h3_3_4 : sinTest 3 2 tile3 bank3_3 = true := by decide +kernel
theorem h3_3_5 : modeTest 3 2 tile3 bank3_3 0 = true := by decide +kernel
theorem h3_3_6 : modeTest 3 2 tile3 bank3_3 1 = true := by decide +kernel
theorem h3_3_7 : modeTest 3 2 tile3 bank3_3 2 = true := by decide +kernel
theorem h3_3_8 : modeTest 3 2 tile3 bank3_3 3 = true := by decide +kernel
theorem h3_3_9 : modeTest 3 2 tile3 bank3_3 4 = true := by decide +kernel
theorem h3_3_10 : modeTest 3 2 tile3 bank3_3 5 = true := by decide +kernel
theorem h3_3_11 : modeTest 3 2 tile3 bank3_3 6 = true := by decide +kernel
theorem h3_3_12 : modeTest 3 2 tile3 bank3_3 7 = true := by decide +kernel
theorem h3_3_13 : modeTest 3 2 tile3 bank3_3 8 = true := by decide +kernel
theorem h3_3_14 : modeTest 3 2 tile3 bank3_3 9 = true := by decide +kernel

theorem valid3_3 : Valid 3 4 5 2 tile3 bank3_3 := by
  refine ⟨h3_3_0,h3_3_1,h3_3_2,h3_3_3,h3_3_4,?_,verify3_3⟩
  intro n hn
  interval_cases n
  · exact h3_3_5
  · exact h3_3_6
  · exact h3_3_7
  · exact h3_3_8
  · exact h3_3_9
  · exact h3_3_10
  · exact h3_3_11
  · exact h3_3_12
  · exact h3_3_13
  · exact h3_3_14

theorem h3_4_0 : tableTest 3 4 tile4 bank3_4 = true := by decide +kernel
theorem h3_4_1 : reTest 3 5 tile4 bank3_4 = true := by decide +kernel
theorem h3_4_2 : imTest 3 5 tile4 bank3_4 = true := by decide +kernel
theorem h3_4_3 : freqTest 3 tile4 bank3_4 = true := by decide +kernel
theorem h3_4_4 : sinTest 3 3 tile4 bank3_4 = true := by decide +kernel
theorem h3_4_5 : modeTest 3 3 tile4 bank3_4 0 = true := by decide +kernel
theorem h3_4_6 : modeTest 3 3 tile4 bank3_4 1 = true := by decide +kernel
theorem h3_4_7 : modeTest 3 3 tile4 bank3_4 2 = true := by decide +kernel
theorem h3_4_8 : modeTest 3 3 tile4 bank3_4 3 = true := by decide +kernel
theorem h3_4_9 : modeTest 3 3 tile4 bank3_4 4 = true := by decide +kernel
theorem h3_4_10 : modeTest 3 3 tile4 bank3_4 5 = true := by decide +kernel
theorem h3_4_11 : modeTest 3 3 tile4 bank3_4 6 = true := by decide +kernel
theorem h3_4_12 : modeTest 3 3 tile4 bank3_4 7 = true := by decide +kernel
theorem h3_4_13 : modeTest 3 3 tile4 bank3_4 8 = true := by decide +kernel
theorem h3_4_14 : modeTest 3 3 tile4 bank3_4 9 = true := by decide +kernel

theorem valid3_4 : Valid 3 4 5 3 tile4 bank3_4 := by
  refine ⟨h3_4_0,h3_4_1,h3_4_2,h3_4_3,h3_4_4,?_,verify3_4⟩
  intro n hn
  interval_cases n
  · exact h3_4_5
  · exact h3_4_6
  · exact h3_4_7
  · exact h3_4_8
  · exact h3_4_9
  · exact h3_4_10
  · exact h3_4_11
  · exact h3_4_12
  · exact h3_4_13
  · exact h3_4_14

theorem h3_5_0 : tableTest 3 5 tile5 bank3_5 = true := by decide +kernel
theorem h3_5_1 : reTest 3 5 tile5 bank3_5 = true := by decide +kernel
theorem h3_5_2 : imTest 3 5 tile5 bank3_5 = true := by decide +kernel
theorem h3_5_3 : freqTest 3 tile5 bank3_5 = true := by decide +kernel
theorem h3_5_4 : sinTest 3 3 tile5 bank3_5 = true := by decide +kernel
theorem h3_5_5 : modeTest 3 3 tile5 bank3_5 0 = true := by decide +kernel
theorem h3_5_6 : modeTest 3 3 tile5 bank3_5 1 = true := by decide +kernel
theorem h3_5_7 : modeTest 3 3 tile5 bank3_5 2 = true := by decide +kernel
theorem h3_5_8 : modeTest 3 3 tile5 bank3_5 3 = true := by decide +kernel
theorem h3_5_9 : modeTest 3 3 tile5 bank3_5 4 = true := by decide +kernel
theorem h3_5_10 : modeTest 3 3 tile5 bank3_5 5 = true := by decide +kernel
theorem h3_5_11 : modeTest 3 3 tile5 bank3_5 6 = true := by decide +kernel
theorem h3_5_12 : modeTest 3 3 tile5 bank3_5 7 = true := by decide +kernel
theorem h3_5_13 : modeTest 3 3 tile5 bank3_5 8 = true := by decide +kernel
theorem h3_5_14 : modeTest 3 3 tile5 bank3_5 9 = true := by decide +kernel

theorem valid3_5 : Valid 3 5 5 3 tile5 bank3_5 := by
  refine ⟨h3_5_0,h3_5_1,h3_5_2,h3_5_3,h3_5_4,?_,verify3_5⟩
  intro n hn
  interval_cases n
  · exact h3_5_5
  · exact h3_5_6
  · exact h3_5_7
  · exact h3_5_8
  · exact h3_5_9
  · exact h3_5_10
  · exact h3_5_11
  · exact h3_5_12
  · exact h3_5_13
  · exact h3_5_14

theorem h3_6_0 : tableTest 3 5 tile6 bank3_6 = true := by decide +kernel
theorem h3_6_1 : reTest 3 5 tile6 bank3_6 = true := by decide +kernel
theorem h3_6_2 : imTest 3 5 tile6 bank3_6 = true := by decide +kernel
theorem h3_6_3 : freqTest 4 tile6 bank3_6 = true := by decide +kernel
theorem h3_6_4 : sinTest 3 4 tile6 bank3_6 = true := by decide +kernel
theorem h3_6_5 : modeTest 3 4 tile6 bank3_6 0 = true := by decide +kernel
theorem h3_6_6 : modeTest 3 4 tile6 bank3_6 1 = true := by decide +kernel
theorem h3_6_7 : modeTest 3 4 tile6 bank3_6 2 = true := by decide +kernel
theorem h3_6_8 : modeTest 3 4 tile6 bank3_6 3 = true := by decide +kernel
theorem h3_6_9 : modeTest 3 4 tile6 bank3_6 4 = true := by decide +kernel
theorem h3_6_10 : modeTest 3 4 tile6 bank3_6 5 = true := by decide +kernel
theorem h3_6_11 : modeTest 3 4 tile6 bank3_6 6 = true := by decide +kernel
theorem h3_6_12 : modeTest 3 4 tile6 bank3_6 7 = true := by decide +kernel
theorem h3_6_13 : modeTest 3 4 tile6 bank3_6 8 = true := by decide +kernel
theorem h3_6_14 : modeTest 3 4 tile6 bank3_6 9 = true := by decide +kernel

theorem valid3_6 : Valid 3 5 5 4 tile6 bank3_6 := by
  refine ⟨h3_6_0,h3_6_1,h3_6_2,h3_6_3,h3_6_4,?_,verify3_6⟩
  intro n hn
  interval_cases n
  · exact h3_6_5
  · exact h3_6_6
  · exact h3_6_7
  · exact h3_6_8
  · exact h3_6_9
  · exact h3_6_10
  · exact h3_6_11
  · exact h3_6_12
  · exact h3_6_13
  · exact h3_6_14

theorem h3_7_0 : tableTest 3 5 tile7 bank3_7 = true := by decide +kernel
theorem h3_7_1 : reTest 3 6 tile7 bank3_7 = true := by decide +kernel
theorem h3_7_2 : imTest 3 6 tile7 bank3_7 = true := by decide +kernel
theorem h3_7_3 : freqTest 4 tile7 bank3_7 = true := by decide +kernel
theorem h3_7_4 : sinTest 3 4 tile7 bank3_7 = true := by decide +kernel
theorem h3_7_5 : modeTest 3 4 tile7 bank3_7 0 = true := by decide +kernel
theorem h3_7_6 : modeTest 3 4 tile7 bank3_7 1 = true := by decide +kernel
theorem h3_7_7 : modeTest 3 4 tile7 bank3_7 2 = true := by decide +kernel
theorem h3_7_8 : modeTest 3 4 tile7 bank3_7 3 = true := by decide +kernel
theorem h3_7_9 : modeTest 3 4 tile7 bank3_7 4 = true := by decide +kernel
theorem h3_7_10 : modeTest 3 4 tile7 bank3_7 5 = true := by decide +kernel
theorem h3_7_11 : modeTest 3 4 tile7 bank3_7 6 = true := by decide +kernel
theorem h3_7_12 : modeTest 3 4 tile7 bank3_7 7 = true := by decide +kernel
theorem h3_7_13 : modeTest 3 4 tile7 bank3_7 8 = true := by decide +kernel
theorem h3_7_14 : modeTest 3 4 tile7 bank3_7 9 = true := by decide +kernel

theorem valid3_7 : Valid 3 5 6 4 tile7 bank3_7 := by
  refine ⟨h3_7_0,h3_7_1,h3_7_2,h3_7_3,h3_7_4,?_,verify3_7⟩
  intro n hn
  interval_cases n
  · exact h3_7_5
  · exact h3_7_6
  · exact h3_7_7
  · exact h3_7_8
  · exact h3_7_9
  · exact h3_7_10
  · exact h3_7_11
  · exact h3_7_12
  · exact h3_7_13
  · exact h3_7_14

theorem h3_8_0 : tableTest 3 5 tile8 bank3_8 = true := by decide +kernel
theorem h3_8_1 : reTest 3 6 tile8 bank3_8 = true := by decide +kernel
theorem h3_8_2 : imTest 3 6 tile8 bank3_8 = true := by decide +kernel
theorem h3_8_3 : freqTest 5 tile8 bank3_8 = true := by decide +kernel
theorem h3_8_4 : sinTest 3 5 tile8 bank3_8 = true := by decide +kernel
theorem h3_8_5 : modeTest 3 5 tile8 bank3_8 0 = true := by decide +kernel
theorem h3_8_6 : modeTest 3 5 tile8 bank3_8 1 = true := by decide +kernel
theorem h3_8_7 : modeTest 3 5 tile8 bank3_8 2 = true := by decide +kernel
theorem h3_8_8 : modeTest 3 5 tile8 bank3_8 3 = true := by decide +kernel
theorem h3_8_9 : modeTest 3 5 tile8 bank3_8 4 = true := by decide +kernel
theorem h3_8_10 : modeTest 3 5 tile8 bank3_8 5 = true := by decide +kernel
theorem h3_8_11 : modeTest 3 5 tile8 bank3_8 6 = true := by decide +kernel
theorem h3_8_12 : modeTest 3 5 tile8 bank3_8 7 = true := by decide +kernel
theorem h3_8_13 : modeTest 3 5 tile8 bank3_8 8 = true := by decide +kernel
theorem h3_8_14 : modeTest 3 5 tile8 bank3_8 9 = true := by decide +kernel

theorem valid3_8 : Valid 3 5 6 5 tile8 bank3_8 := by
  refine ⟨h3_8_0,h3_8_1,h3_8_2,h3_8_3,h3_8_4,?_,verify3_8⟩
  intro n hn
  interval_cases n
  · exact h3_8_5
  · exact h3_8_6
  · exact h3_8_7
  · exact h3_8_8
  · exact h3_8_9
  · exact h3_8_10
  · exact h3_8_11
  · exact h3_8_12
  · exact h3_8_13
  · exact h3_8_14

theorem h3_9_0 : tableTest 3 6 tile9 bank3_9 = true := by decide +kernel
theorem h3_9_1 : reTest 3 6 tile9 bank3_9 = true := by decide +kernel
theorem h3_9_2 : imTest 3 6 tile9 bank3_9 = true := by decide +kernel
theorem h3_9_3 : freqTest 5 tile9 bank3_9 = true := by decide +kernel
theorem h3_9_4 : sinTest 3 5 tile9 bank3_9 = true := by decide +kernel
theorem h3_9_5 : modeTest 3 5 tile9 bank3_9 0 = true := by decide +kernel
theorem h3_9_6 : modeTest 3 5 tile9 bank3_9 1 = true := by decide +kernel
theorem h3_9_7 : modeTest 3 5 tile9 bank3_9 2 = true := by decide +kernel
theorem h3_9_8 : modeTest 3 5 tile9 bank3_9 3 = true := by decide +kernel
theorem h3_9_9 : modeTest 3 5 tile9 bank3_9 4 = true := by decide +kernel
theorem h3_9_10 : modeTest 3 5 tile9 bank3_9 5 = true := by decide +kernel
theorem h3_9_11 : modeTest 3 5 tile9 bank3_9 6 = true := by decide +kernel
theorem h3_9_12 : modeTest 3 5 tile9 bank3_9 7 = true := by decide +kernel
theorem h3_9_13 : modeTest 3 5 tile9 bank3_9 8 = true := by decide +kernel
theorem h3_9_14 : modeTest 3 5 tile9 bank3_9 9 = true := by decide +kernel

theorem valid3_9 : Valid 3 6 6 5 tile9 bank3_9 := by
  refine ⟨h3_9_0,h3_9_1,h3_9_2,h3_9_3,h3_9_4,?_,verify3_9⟩
  intro n hn
  interval_cases n
  · exact h3_9_5
  · exact h3_9_6
  · exact h3_9_7
  · exact h3_9_8
  · exact h3_9_9
  · exact h3_9_10
  · exact h3_9_11
  · exact h3_9_12
  · exact h3_9_13
  · exact h3_9_14

end VortexM2.Orchid
