import VortexM2.BoxesRemainder
import VortexM2.BoxesTo21
import VortexM2.BoxR2G21I0N10
import VortexM2.BoxR3G21I0N10
import VortexM2.BoxR2G22I0N10
import VortexM2.BoxR3G22I0N10
import VortexM2.BoxR2G23I0N10
import VortexM2.BoxR3G23I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G21I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 21 10
    (6665890236217562) (54859221803327545012903426990) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 21)
      P2G21I0.result)
      P2G21I1.result)
      P2G21I2.result)
      P2G21I3.result)
      P2G21I4.result)
      P2G21I5.result)
      P2G21I6.result)
      P2G21I7.result)
      P2G21I8.result)
      P2G21I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G21 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 21 (6665890236217562) (54859221803327545012903426990) :=
  sub2G21I10

theorem head2N22 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 22 (13312785210638517) (1207317643411908317130283690154) :=
  sum_to (advance (head2N21) line2G21) (by decide +kernel) (by decide +kernel)

theorem sub2G22I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 22 10
    (13352603875409728) (54856422153287321834307859447) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 22)
      P2G22I0.result)
      P2G22I1.result)
      P2G22I2.result)
      P2G22I3.result)
      P2G22I4.result)
      P2G22I5.result)
      P2G22I6.result)
      P2G22I7.result)
      P2G22I8.result)
      P2G22I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G22 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 22 (13352603875409728) (54856422153287321834307859447) :=
  sub2G22I10

theorem head2N23 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 23 (26665389086048245) (1262174065565195638964591549601) :=
  sum_to (advance (head2N22) line2G22) (by decide +kernel) (by decide +kernel)

theorem sub2G23I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 23 10
    (26748957273610789) (54853413228909281375509617515) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 23)
      P2G23I0.result)
      P2G23I1.result)
      P2G23I2.result)
      P2G23I3.result)
      P2G23I4.result)
      P2G23I5.result)
      P2G23I6.result)
      P2G23I7.result)
      P2G23I8.result)
      P2G23I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G23 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 23 (26748957273610789) (54853413228909281375509617515) :=
  sub2G23I10

theorem head2N24 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 24 (53414346359659034) (1317027478794104920340101167116) :=
  sum_to (advance (head2N23) line2G23) (by decide +kernel) (by decide +kernel)

abbrev Rest2N24 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 24 (53414346359659034) (1317027478794104920340101167116)
theorem close2N24 (h : Rest2N24) : Second :=
  stitch (by decide) head2N24 h

theorem sub3G21I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 21 10
    (6379115907305975) (54910644213974587148245361965) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 21)
      P3G21I0.result)
      P3G21I1.result)
      P3G21I2.result)
      P3G21I3.result)
      P3G21I4.result)
      P3G21I5.result)
      P3G21I6.result)
      P3G21I7.result)
      P3G21I8.result)
      P3G21I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G21 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 21 (6379115907305975) (54910644213974587148245361965) :=
  sub3G21I10

theorem head3N22 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 22 (12752475363474963) (1208076982592345436494791927563) :=
  sum_to (advance (head3N21) line3G21) (by decide +kernel) (by decide +kernel)

theorem sub3G22I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 22 10
    (12764506923176573) (54910360113440720808327997445) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 22)
      P3G22I0.result)
      P3G22I1.result)
      P3G22I2.result)
      P3G22I3.result)
      P3G22I4.result)
      P3G22I5.result)
      P3G22I6.result)
      P3G22I7.result)
      P3G22I8.result)
      P3G22I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G22 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 22 (12764506923176573) (54910360113440720808327997445) :=
  sub3G22I10

theorem head3N23 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 23 (25516982286651536) (1262987342705786157303119925008) :=
  sum_to (advance (head3N22) line3G22) (by decide +kernel) (by decide +kernel)

theorem sub3G23I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 23 10
    (25542158491161001) (54910055787036142841835118976) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 23)
      P3G23I0.result)
      P3G23I1.result)
      P3G23I2.result)
      P3G23I3.result)
      P3G23I4.result)
      P3G23I5.result)
      P3G23I6.result)
      P3G23I7.result)
      P3G23I8.result)
      P3G23I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G23 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 23 (25542158491161001) (54910055787036142841835118976) :=
  sub3G23I10

theorem head3N24 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 24 (51059140777812537) (1317897398492822300144955043984) :=
  sum_to (advance (head3N23) line3G23) (by decide +kernel) (by decide +kernel)

abbrev Rest3N24 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 24 (51059140777812537) (1317897398492822300144955043984)
theorem close3N24 (h : Rest3N24) : Third :=
  stitch (by decide) head3N24 h

end
end VortexM2.Boxes
