import VortexM2.BoxesRemainder
import VortexM2.BoxesTo11
import VortexM2.BoxR2G11I0N10
import VortexM2.BoxR3G11I0N10
import VortexM2.BoxR2G12I0N10
import VortexM2.BoxR3G12I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G11I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 11 10
    (6429654477746) (54879023826275715134343219679) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 11)
      P2G11I0.result)
      P2G11I1.result)
      P2G11I2.result)
      P2G11I3.result)
      P2G11I4.result)
      P2G11I5.result)
      P2G11I6.result)
      P2G11I7.result)
      P2G11I8.result)
      P2G11I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G11 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 11 (6429654477746) (54879023826275715134343219679) :=
  sub2G11I10

theorem head2N12 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 12 (12843995526192) (658626025520774586765335533428) :=
  sum_to (advance (head2N11) line2G11) (by decide +kernel) (by decide +kernel)

theorem sub2G12I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 12 10
    (12872463789462) (54877546398410447036251025525) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 12)
      P2G12I0.result)
      P2G12I1.result)
      P2G12I2.result)
      P2G12I3.result)
      P2G12I4.result)
      P2G12I5.result)
      P2G12I6.result)
      P2G12I7.result)
      P2G12I8.result)
      P2G12I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G12 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 12 (12872463789462) (54877546398410447036251025525) :=
  sub2G12I10

theorem head2N13 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 13 (25716459315654) (713503571919185033801586558953) :=
  sum_to (advance (head2N12) line2G12) (by decide +kernel) (by decide +kernel)

abbrev Rest2N13 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 13 (25716459315654) (713503571919185033801586558953)
theorem close2N13 (h : Rest2N13) : Second :=
  stitch (by decide) head2N13 h

theorem sub3G11I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 11 10
    (6205179290481) (54912682322365136682966251755) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 11)
      P3G11I0.result)
      P3G11I1.result)
      P3G11I2.result)
      P3G11I3.result)
      P3G11I4.result)
      P3G11I5.result)
      P3G11I6.result)
      P3G11I7.result)
      P3G11I8.result)
      P3G11I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G11 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 11 (6205179290481) (54912682322365136682966251755) :=
  sub3G11I10

theorem head3N12 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 12 (12403558554123) (658960353096258966009340927114) :=
  sum_to (advance (head3N11) line3G11) (by decide +kernel) (by decide +kernel)

theorem sub3G12I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 12 10
    (12414418103873) (54912528359791672860177273154) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 12)
      P3G12I0.result)
      P3G12I1.result)
      P3G12I2.result)
      P3G12I3.result)
      P3G12I4.result)
      P3G12I5.result)
      P3G12I6.result)
      P3G12I7.result)
      P3G12I8.result)
      P3G12I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G12 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 12 (12414418103873) (54912528359791672860177273154) :=
  sub3G12I10

theorem head3N13 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 13 (24817976657996) (713872881456050638869518200268) :=
  sum_to (advance (head3N12) line3G12) (by decide +kernel) (by decide +kernel)

abbrev Rest3N13 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 13 (24817976657996) (713872881456050638869518200268)
theorem close3N13 (h : Rest3N13) : Third :=
  stitch (by decide) head3N13 h

end
end VortexM2.Boxes
