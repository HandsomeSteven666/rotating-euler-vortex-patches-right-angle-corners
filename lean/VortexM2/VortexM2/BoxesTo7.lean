import VortexM2.BoxesRemainder
import VortexM2.BoxesTo4
import VortexM2.BoxR2G4I0N10
import VortexM2.BoxR3G4I0N10
import VortexM2.BoxR2G5I0N10
import VortexM2.BoxR3G5I0N10
import VortexM2.BoxR2G6I0N10
import VortexM2.BoxR3G6I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G4I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 4 10
    (49921084900) (54887371295975659038182489552) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 4)
      P2G4I0.result)
      P2G4I1.result)
      P2G4I2.result)
      P2G4I3.result)
      P2G4I4.result)
      P2G4I5.result)
      P2G4I6.result)
      P2G4I7.result)
      P2G4I8.result)
      P2G4I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G4 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 4 (49921084900) (54887371295975659038182489552) :=
  sub2G4I10

theorem head2N5 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 5 (96660925339) (274446031277725874293595877471) :=
  sum_to (advance (head2N4) line2G4) (by decide +kernel) (by decide +kernel)

theorem sub2G5I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 5 10
    (99921664765) (54886359088074270181805021290) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 5)
      P2G5I0.result)
      P2G5I1.result)
      P2G5I2.result)
      P2G5I3.result)
      P2G5I4.result)
      P2G5I5.result)
      P2G5I6.result)
      P2G5I7.result)
      P2G5I8.result)
      P2G5I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G5 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 5 (99921664765) (54886359088074270181805021290) :=
  sub2G5I10

theorem head2N6 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 6 (196582590104) (329332390365800144475400898761) :=
  sum_to (advance (head2N5) line2G5) (by decide +kernel) (by decide +kernel)

theorem sub2G6I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 6 10
    (200007938536) (54885293712092093583181192975) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 6)
      P2G6I0.result)
      P2G6I1.result)
      P2G6I2.result)
      P2G6I3.result)
      P2G6I4.result)
      P2G6I5.result)
      P2G6I6.result)
      P2G6I7.result)
      P2G6I8.result)
      P2G6I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G6 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 6 (200007938536) (54885293712092093583181192975) :=
  sub2G6I10

theorem head2N7 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 7 (396590528640) (384217684077892238058582091736) :=
  sum_to (advance (head2N6) line2G6) (by decide +kernel) (by decide +kernel)

abbrev Rest2N7 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 7 (396590528640) (384217684077892238058582091736)
theorem close2N7 (h : Rest2N7) : Second :=
  stitch (by decide) head2N7 h

theorem sub3G4I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 4 10
    (48381455802) (54913558843063409044473510133) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 4)
      P3G4I0.result)
      P3G4I1.result)
      P3G4I2.result)
      P3G4I3.result)
      P3G4I4.result)
      P3G4I5.result)
      P3G4I6.result)
      P3G4I7.result)
      P3G4I8.result)
      P3G4I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G4 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 4 (48381455802) (54913558843063409044473510133) :=
  sub3G4I10

theorem head3N5 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 5 (93719918574) (274568766472934967637488143576) :=
  sum_to (advance (head3N4) line3G4) (by decide +kernel) (by decide +kernel)

theorem sub3G5I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 5 10
    (96787740073) (54913451924185581191956497244) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 5)
      P3G5I0.result)
      P3G5I1.result)
      P3G5I2.result)
      P3G5I3.result)
      P3G5I4.result)
      P3G5I5.result)
      P3G5I6.result)
      P3G5I7.result)
      P3G5I8.result)
      P3G5I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G5 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 5 (96787740073) (54913451924185581191956497244) :=
  sub3G5I10

theorem head3N6 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 6 (190507658647) (329482218397120548829444640820) :=
  sum_to (advance (head3N5) line3G5) (by decide +kernel) (by decide +kernel)

theorem sub3G6I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 6 10
    (193626812639) (54913339585245550943975428490) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 6)
      P3G6I0.result)
      P3G6I1.result)
      P3G6I2.result)
      P3G6I3.result)
      P3G6I4.result)
      P3G6I5.result)
      P3G6I6.result)
      P3G6I7.result)
      P3G6I8.result)
      P3G6I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G6 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 6 (193626812639) (54913339585245550943975428490) :=
  sub3G6I10

theorem head3N7 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 7 (384134471286) (384395557982366099773420069310) :=
  sum_to (advance (head3N6) line3G6) (by decide +kernel) (by decide +kernel)

abbrev Rest3N7 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 7 (384134471286) (384395557982366099773420069310)
theorem close3N7 (h : Rest3N7) : Third :=
  stitch (by decide) head3N7 h

end
end VortexM2.Boxes
