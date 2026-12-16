import VortexM2.BoxesRemainder
import VortexM2.BoxesTo8
import VortexM2.BoxR2G8I0N10
import VortexM2.BoxR3G8I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G8I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 8 10
    (801420994661) (54882987955359902531296877684) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 8)
      P2G8I0.result)
      P2G8I1.result)
      P2G8I2.result)
      P2G8I3.result)
      P2G8I4.result)
      P2G8I5.result)
      P2G8I6.result)
      P2G8I7.result)
      P2G8I8.result)
      P2G8I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G8 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 8 (801420994661) (54882987955359902531296877684) :=
  sub2G8I10

theorem head2N9 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 9 (1598368462902) (493984843412052296318540348236) :=
  sum_to (advance (head2N8) line2G8) (by decide +kernel) (by decide +kernel)

abbrev Rest2N9 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 9 (1598368462902) (493984843412052296318540348236)
theorem close2N9 (h : Rest2N9) : Second :=
  stitch (by decide) head2N9 h

theorem sub3G8I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 8 10
    (774939422549) (54913097123270981626236340797) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 8)
      P3G8I0.result)
      P3G8I1.result)
      P3G8I2.result)
      P3G8I3.result)
      P3G8I4.result)
      P3G8I5.result)
      P3G8I6.result)
      P3G8I7.result)
      P3G8I8.result)
      P3G8I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G8 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 8 (774939422549) (54913097123270981626236340797) :=
  sub3G8I10

theorem head3N9 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 9 (1546433707873) (494221876559061403034770328657) :=
  sum_to (advance (head3N8) line3G8) (by decide +kernel) (by decide +kernel)

abbrev Rest3N9 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 9 (1546433707873) (494221876559061403034770328657)
theorem close3N9 (h : Rest3N9) : Third :=
  stitch (by decide) head3N9 h

end
end VortexM2.Boxes
