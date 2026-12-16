import VortexM2.BoxesRemainder
import VortexM2.BoxesTo2
import VortexM2.BoxR2G2I0N10
import VortexM2.BoxR3G2I0N10
import VortexM2.BoxR2G3I0N10
import VortexM2.BoxR3G3I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G2I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 2 10
    (12461381534) (54889249844892102523810762578) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 2)
      P2G2I0.result)
      P2G2I1.result)
      P2G2I2.result)
      P2G2I3.result)
      P2G2I4.result)
      P2G2I5.result)
      P2G2I6.result)
      P2G2I7.result)
      P2G2I8.result)
      P2G2I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G2 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 2 (12461381534) (54889249844892102523810762578) :=
  sub2G2I10

theorem head2N3 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 3 (21798504689) (164670326166620497753673415459) :=
  sum_to (advance (head2N2) line2G2) (by decide +kernel) (by decide +kernel)

theorem sub2G3I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 3 10
    (24941335750) (54888333815129717501739972460) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 3)
      P2G3I0.result)
      P2G3I1.result)
      P2G3I2.result)
      P2G3I3.result)
      P2G3I4.result)
      P2G3I5.result)
      P2G3I6.result)
      P2G3I7.result)
      P2G3I8.result)
      P2G3I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G3 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 3 (24941335750) (54888333815129717501739972460) :=
  sub2G3I10

theorem head2N4 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 4 (46739840439) (219558659981750215255413387919) :=
  sum_to (advance (head2N3) line2G3) (by decide +kernel) (by decide +kernel)

abbrev Rest2N4 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 4 (46739840439) (219558659981750215255413387919)
theorem close2N4 (h : Rest2N4) : Second :=
  stitch (by decide) head2N4 h

theorem sub3G2I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 2 10
    (12089451130) (54913757767027001244820056976) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 2)
      P3G2I0.result)
      P3G2I1.result)
      P3G2I2.result)
      P3G2I3.result)
      P3G2I4.result)
      P3G2I5.result)
      P3G2I6.result)
      P3G2I7.result)
      P3G2I8.result)
      P3G2I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G2 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 2 (12089451130) (54913757767027001244820056976) :=
  sub3G2I10

theorem head3N3 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 3 (21153742636) (164741546944702592546856759075) :=
  sum_to (advance (head3N2) line3G2) (by decide +kernel) (by decide +kernel)

theorem sub3G3I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 3 10
    (24184720136) (54913660685168966046157874368) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 3)
      P3G3I0.result)
      P3G3I1.result)
      P3G3I2.result)
      P3G3I3.result)
      P3G3I4.result)
      P3G3I5.result)
      P3G3I6.result)
      P3G3I7.result)
      P3G3I8.result)
      P3G3I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G3 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 3 (24184720136) (54913660685168966046157874368) :=
  sub3G3I10

theorem head3N4 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 4 (45338462772) (219655207629871558593014633443) :=
  sum_to (advance (head3N3) line3G3) (by decide +kernel) (by decide +kernel)

abbrev Rest3N4 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 4 (45338462772) (219655207629871558593014633443)
theorem close3N4 (h : Rest3N4) : Third :=
  stitch (by decide) head3N4 h

end
end VortexM2.Boxes
