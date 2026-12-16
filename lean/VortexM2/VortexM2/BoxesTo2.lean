import VortexM2.BoxesRemainder
import VortexM2.BoxR2G0I0N1
import VortexM2.BoxR3G0I0N1
import VortexM2.BoxR2G0I1N9
import VortexM2.BoxR3G0I1N9
import VortexM2.BoxR2G1I0N10
import VortexM2.BoxR3G1I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G0I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 0 10
    (3110924776) (54890953990485643866107423558) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 0)
      P2G0I0.result)
      P2G0I1.result)
      P2G0I2.result)
      P2G0I3.result)
      P2G0I4.result)
      P2G0I5.result)
      P2G0I6.result)
      P2G0I7.result)
      P2G0I8.result)
      P2G0I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G0 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 0 (3110924776) (54890953990485643866107423558) :=
  sub2G0I10

theorem head2N1 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 1 (3110924776) (54890953990485643866107423558) :=
  sum_to (advance (zero (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2)) line2G0) (by decide +kernel) (by decide +kernel)

theorem sub2G1I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 1 10
    (6226198379) (54890122331242751363755229323) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 1)
      P2G1I0.result)
      P2G1I1.result)
      P2G1I2.result)
      P2G1I3.result)
      P2G1I4.result)
      P2G1I5.result)
      P2G1I6.result)
      P2G1I7.result)
      P2G1I8.result)
      P2G1I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G1 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 1 (6226198379) (54890122331242751363755229323) :=
  sub2G1I10

theorem head2N2 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 2 (9337123155) (109781076321728395229862652881) :=
  sum_to (advance (head2N1) line2G1) (by decide +kernel) (by decide +kernel)

abbrev Rest2N2 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 2 (9337123155) (109781076321728395229862652881)
theorem close2N2 (h : Rest2N2) : Second :=
  stitch (by decide) head2N2 h

theorem sub3G0I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 0 10
    (3020975157) (54913938796811910136408670170) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 0)
      P3G0I0.result)
      P3G0I1.result)
      P3G0I2.result)
      P3G0I3.result)
      P3G0I4.result)
      P3G0I5.result)
      P3G0I6.result)
      P3G0I7.result)
      P3G0I8.result)
      P3G0I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G0 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 0 (3020975157) (54913938796811910136408670170) :=
  sub3G0I10

theorem head3N1 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 1 (3020975157) (54913938796811910136408670170) :=
  sum_to (advance (zero (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3)) line3G0) (by decide +kernel) (by decide +kernel)

theorem sub3G1I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 1 10
    (6043316349) (54913850380863681165628031929) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 1)
      P3G1I0.result)
      P3G1I1.result)
      P3G1I2.result)
      P3G1I3.result)
      P3G1I4.result)
      P3G1I5.result)
      P3G1I6.result)
      P3G1I7.result)
      P3G1I8.result)
      P3G1I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G1 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 1 (6043316349) (54913850380863681165628031929) :=
  sub3G1I10

theorem head3N2 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 2 (9064291506) (109827789177675591302036702099) :=
  sum_to (advance (head3N1) line3G1) (by decide +kernel) (by decide +kernel)

abbrev Rest3N2 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 2 (9064291506) (109827789177675591302036702099)
theorem close3N2 (h : Rest3N2) : Third :=
  stitch (by decide) head3N2 h

end
end VortexM2.Boxes
