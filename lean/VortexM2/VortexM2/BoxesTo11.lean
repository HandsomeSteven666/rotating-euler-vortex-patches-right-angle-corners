import VortexM2.BoxesRemainder
import VortexM2.BoxesTo9
import VortexM2.BoxR2G9I0N10
import VortexM2.BoxR3G9I0N10
import VortexM2.BoxR2G10I0N10
import VortexM2.BoxR3G10I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G9I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 9 10
    (1604308997962) (54881738927252243552350924517) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 9)
      P2G9I0.result)
      P2G9I1.result)
      P2G9I2.result)
      P2G9I3.result)
      P2G9I4.result)
      P2G9I5.result)
      P2G9I6.result)
      P2G9I7.result)
      P2G9I8.result)
      P2G9I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G9 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 9 (1604308997962) (54881738927252243552350924517) :=
  sub2G9I10

theorem head2N10 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 10 (3202677460864) (548866582339304539870891272753) :=
  sum_to (advance (head2N9) line2G9) (by decide +kernel) (by decide +kernel)

theorem sub2G10I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 10 10
    (3211663587582) (54880419355194331760101040996) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 10)
      P2G10I0.result)
      P2G10I1.result)
      P2G10I2.result)
      P2G10I3.result)
      P2G10I4.result)
      P2G10I5.result)
      P2G10I6.result)
      P2G10I7.result)
      P2G10I8.result)
      P2G10I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G10 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 10 (3211663587582) (54880419355194331760101040996) :=
  sub2G10I10

theorem head2N11 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 11 (6414341048446) (603747001694498871630992313749) :=
  sum_to (advance (head2N10) line2G10) (by decide +kernel) (by decide +kernel)

abbrev Rest2N11 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 11 (6414341048446) (603747001694498871630992313749)
theorem close2N11 (h : Rest2N11) : Second :=
  stitch (by decide) head2N11 h

theorem sub3G9I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 9 10
    (1550334059475) (54912966153212506581644913570) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 9)
      P3G9I0.result)
      P3G9I1.result)
      P3G9I2.result)
      P3G9I3.result)
      P3G9I4.result)
      P3G9I5.result)
      P3G9I6.result)
      P3G9I7.result)
      P3G9I8.result)
      P3G9I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G9 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 9 (1550334059475) (54912966153212506581644913570) :=
  sub3G9I10

theorem head3N10 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 10 (3096767767348) (549134842712273909616415242227) :=
  sum_to (advance (head3N9) line3G9) (by decide +kernel) (by decide +kernel)

theorem sub3G10I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 10 10
    (3101611496294) (54912828061619919709959433132) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 10)
      P3G10I0.result)
      P3G10I1.result)
      P3G10I2.result)
      P3G10I3.result)
      P3G10I4.result)
      P3G10I5.result)
      P3G10I6.result)
      P3G10I7.result)
      P3G10I8.result)
      P3G10I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G10 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 10 (3101611496294) (54912828061619919709959433132) :=
  sub3G10I10

theorem head3N11 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 11 (6198379263642) (604047670773893829326374675359) :=
  sum_to (advance (head3N10) line3G10) (by decide +kernel) (by decide +kernel)

abbrev Rest3N11 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 11 (6198379263642) (604047670773893829326374675359)
theorem close3N11 (h : Rest3N11) : Third :=
  stitch (by decide) head3N11 h

end
end VortexM2.Boxes
