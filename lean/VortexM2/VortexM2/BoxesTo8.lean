import VortexM2.BoxesRemainder
import VortexM2.BoxesTo7
import VortexM2.BoxR2G7I0N10
import VortexM2.BoxR3G7I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G7I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 7 10
    (400356939601) (54884171378800155728661378816) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 7)
      P2G7I0.result)
      P2G7I1.result)
      P2G7I2.result)
      P2G7I3.result)
      P2G7I4.result)
      P2G7I5.result)
      P2G7I6.result)
      P2G7I7.result)
      P2G7I8.result)
      P2G7I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G7 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 7 (400356939601) (54884171378800155728661378816) :=
  sub2G7I10

theorem head2N8 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 8 (796947468241) (439101855456692393787243470552) :=
  sum_to (advance (head2N7) line2G7) (by decide +kernel) (by decide +kernel)

abbrev Rest2N8 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 8 (796947468241) (439101855456692393787243470552)
theorem close2N8 (h : Rest2N8) : Second :=
  stitch (by decide) head2N8 h

theorem sub3G7I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 7 10
    (387359814038) (54913221453424321635113918550) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 7)
      P3G7I0.result)
      P3G7I1.result)
      P3G7I2.result)
      P3G7I3.result)
      P3G7I4.result)
      P3G7I5.result)
      P3G7I6.result)
      P3G7I7.result)
      P3G7I8.result)
      P3G7I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G7 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 7 (387359814038) (54913221453424321635113918550) :=
  sub3G7I10

theorem head3N8 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 8 (771494285324) (439308779435790421408533987860) :=
  sum_to (advance (head3N7) line3G7) (by decide +kernel) (by decide +kernel)

abbrev Rest3N8 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 8 (771494285324) (439308779435790421408533987860)
theorem close3N8 (h : Rest3N8) : Third :=
  stitch (by decide) head3N8 h

end
end VortexM2.Boxes
