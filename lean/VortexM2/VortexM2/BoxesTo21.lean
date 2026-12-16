import VortexM2.BoxesRemainder
import VortexM2.BoxesTo18
import VortexM2.BoxR2G18I0N10
import VortexM2.BoxR3G18I0N10
import VortexM2.BoxR2G19I0N10
import VortexM2.BoxR3G19I0N10
import VortexM2.BoxR2G20I0N10
import VortexM2.BoxR3G20I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G18I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 18 10
    (829681988575425) (54866544484582772828086385948) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 18)
      P2G18I0.result)
      P2G18I1.result)
      P2G18I2.result)
      P2G18I3.result)
      P2G18I4.result)
      P2G18I5.result)
      P2G18I6.result)
      P2G18I7.result)
      P2G18I8.result)
      P2G18I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G18 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 18 (829681988575425) (54866544484582772828086385948) :=
  sub2G18I10

theorem head2N19 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 19 (1657286531641122) (1042732323448796672766253904737) :=
  sum_to (advance (head2N18) line2G18) (by decide +kernel) (by decide +kernel)

theorem sub2G19I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 19 10
    (1661624828778537) (54864267020936829649317432750) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 19)
      P2G19I0.result)
      P2G19I1.result)
      P2G19I2.result)
      P2G19I3.result)
      P2G19I4.result)
      P2G19I5.result)
      P2G19I6.result)
      P2G19I7.result)
      P2G19I8.result)
      P2G19I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G19 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 19 (1661624828778537) (54864267020936829649317432750) :=
  sub2G19I10

theorem head2N20 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 20 (3318911360419659) (1097596590469733502415571337487) :=
  sum_to (advance (head2N19) line2G19) (by decide +kernel) (by decide +kernel)

theorem sub2G20I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 20 10
    (3327983614001296) (54861831138847269701808925677) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 20)
      P2G20I0.result)
      P2G20I1.result)
      P2G20I2.result)
      P2G20I3.result)
      P2G20I4.result)
      P2G20I5.result)
      P2G20I6.result)
      P2G20I7.result)
      P2G20I8.result)
      P2G20I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G20 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 20 (3327983614001296) (54861831138847269701808925677) :=
  sub2G20I10

theorem head2N21 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 21 (6646894974420955) (1152458421608580772117380263164) :=
  sum_to (advance (head2N20) line2G20) (by decide +kernel) (by decide +kernel)

abbrev Rest2N21 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 21 (6646894974420955) (1152458421608580772117380263164)
theorem close2N21 (h : Rest2N21) : Second :=
  stitch (by decide) head2N21 h

theorem sub3G18I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 18 10
    (796312548413163) (54911391799146991776650517141) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 18)
      P3G18I0.result)
      P3G18I1.result)
      P3G18I2.result)
      P3G18I3.result)
      P3G18I4.result)
      P3G18I5.result)
      P3G18I6.result)
      P3G18I7.result)
      P3G18I8.result)
      P3G18I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G18 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 18 (796312548413163) (54911391799146991776650517141) :=
  sub3G18I10

theorem head3N19 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 19 (1591988910382379) (1043344269964966351405112303388) :=
  sum_to (advance (head3N18) line3G18) (by decide +kernel) (by decide +kernel)

theorem sub3G19I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 19 10
    (1593312000150357) (54911158570022345195683210067) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 19)
      P3G19I0.result)
      P3G19I1.result)
      P3G19I2.result)
      P3G19I3.result)
      P3G19I4.result)
      P3G19I5.result)
      P3G19I6.result)
      P3G19I7.result)
      P3G19I8.result)
      P3G19I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G19 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 19 (1593312000150357) (54911158570022345195683210067) :=
  sub3G19I10

theorem head3N20 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 20 (3185300910532736) (1098255428534988696600795513455) :=
  sum_to (advance (head3N19) line3G19) (by decide +kernel) (by decide +kernel)

theorem sub3G20I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 20 10
    (3188058545636252) (54910909843382152745751052143) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 20)
      P3G20I0.result)
      P3G20I1.result)
      P3G20I2.result)
      P3G20I3.result)
      P3G20I4.result)
      P3G20I5.result)
      P3G20I6.result)
      P3G20I7.result)
      P3G20I8.result)
      P3G20I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G20 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 20 (3188058545636252) (54910909843382152745751052143) :=
  sub3G20I10

theorem head3N21 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 21 (6373359456168988) (1153166338378370849346546565598) :=
  sum_to (advance (head3N20) line3G20) (by decide +kernel) (by decide +kernel)

abbrev Rest3N21 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 21 (6373359456168988) (1153166338378370849346546565598)
theorem close3N21 (h : Rest3N21) : Third :=
  stitch (by decide) head3N21 h

end
end VortexM2.Boxes
