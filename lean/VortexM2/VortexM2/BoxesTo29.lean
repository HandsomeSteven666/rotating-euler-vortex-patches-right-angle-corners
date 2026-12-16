import VortexM2.BoxesRemainder
import VortexM2.BoxesTo24
import VortexM2.BoxR2G24I0N10
import VortexM2.BoxR3G24I0N10
import VortexM2.BoxR2G25I0N10
import VortexM2.BoxR3G25I0N10
import VortexM2.BoxR2G26I0N10
import VortexM2.BoxR3G26I0N10
import VortexM2.BoxR2G27I0N10
import VortexM2.BoxR3G27I0N10
import VortexM2.BoxR2G28I0N10
import VortexM2.BoxR3G28I0N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem sub2G24I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 24 10
    (53589945519546454) (54850173650361643402693333513) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 24)
      P2G24I0.result)
      P2G24I1.result)
      P2G24I2.result)
      P2G24I3.result)
      P2G24I4.result)
      P2G24I5.result)
      P2G24I6.result)
      P2G24I7.result)
      P2G24I8.result)
      P2G24I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G24 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 24 (53589945519546454) (54850173650361643402693333513) :=
  sub2G24I10

theorem head2N25 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 25 (107004291879205488) (1371877652444466563742794500629) :=
  sum_to (advance (head2N24) line2G24) (by decide +kernel) (by decide +kernel)

theorem sub2G25I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 25 10
    (107373739151022398) (54846679237665969469819515992) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 25)
      P2G25I0.result)
      P2G25I1.result)
      P2G25I2.result)
      P2G25I3.result)
      P2G25I4.result)
      P2G25I5.result)
      P2G25I6.result)
      P2G25I7.result)
      P2G25I8.result)
      P2G25I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G25 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 25 (107373739151022398) (54846679237665969469819515992) :=
  sub2G25I10

theorem head2N26 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 26 (214378031030227886) (1426724331682132533212614016621) :=
  sum_to (advance (head2N25) line2G25) (by decide +kernel) (by decide +kernel)

theorem sub2G26I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 26 10
    (215156349026978815) (54842902559081059125903079448) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 26)
      P2G26I0.result)
      P2G26I1.result)
      P2G26I2.result)
      P2G26I3.result)
      P2G26I4.result)
      P2G26I5.result)
      P2G26I6.result)
      P2G26I7.result)
      P2G26I8.result)
      P2G26I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G26 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 26 (215156349026978815) (54842902559081059125903079448) :=
  sub2G26I10

theorem head2N27 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 27 (429534380057206701) (1481567234241213592338517096069) :=
  sum_to (advance (head2N26) line2G26) (by decide +kernel) (by decide +kernel)

theorem sub2G27I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 27 10
    (431176352021445846) (54838812392227117062539149665) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 27)
      P2G27I0.result)
      P2G27I1.result)
      P2G27I2.result)
      P2G27I3.result)
      P2G27I4.result)
      P2G27I5.result)
      P2G27I6.result)
      P2G27I7.result)
      P2G27I8.result)
      P2G27I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G27 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 27 (431176352021445846) (54838812392227117062539149665) :=
  sub2G27I10

theorem head2N28 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 28 (860710732078652547) (1536406046633440709401056245734) :=
  sum_to (advance (head2N27) line2G27) (by decide +kernel) (by decide +kernel)

theorem sub2G28I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 28 10
    (864179785842211943) (54834373078148149168056612027) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 28)
      P2G28I0.result)
      P2G28I1.result)
      P2G28I2.result)
      P2G28I3.result)
      P2G28I4.result)
      P2G28I5.result)
      P2G28I6.result)
      P2G28I7.result)
      P2G28I8.result)
      P2G28I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G28 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 28 (864179785842211943) (54834373078148149168056612027) :=
  sub2G28I10

theorem head2N29 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 29 (1724890517920864490) (1591240419711588858569112857761) :=
  sum_to (advance (head2N28) line2G28) (by decide +kernel) (by decide +kernel)

abbrev Rest2N29 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 29 (1724890517920864490) (1591240419711588858569112857761)
theorem close2N29 (h : Rest2N29) : Second :=
  stitch (by decide) head2N29 h

theorem sub3G24I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 24 10
    (51111881756349490) (54909729266378143745198108461) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 24)
      P3G24I0.result)
      P3G24I1.result)
      P3G24I2.result)
      P3G24I3.result)
      P3G24I4.result)
      P3G24I5.result)
      P3G24I6.result)
      P3G24I7.result)
      P3G24I8.result)
      P3G24I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G24 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 24 (51111881756349490) (54909729266378143745198108461) :=
  sub3G24I10

theorem head3N25 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 25 (102171022534162027) (1372807127759200443890153152445) :=
  sum_to (advance (head3N24) line3G24) (by decide +kernel) (by decide +kernel)

theorem sub3G25I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 25 10
    (102281634563789113) (54909378337422351699793279305) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 25)
      P3G25I0.result)
      P3G25I1.result)
      P3G25I2.result)
      P3G25I3.result)
      P3G25I4.result)
      P3G25I5.result)
      P3G25I6.result)
      P3G25I7.result)
      P3G25I8.result)
      P3G25I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G25 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 25 (102281634563789113) (54909378337422351699793279305) :=
  sub3G25I10

theorem head3N26 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 26 (204452657097951140) (1427716506096622795589946431750) :=
  sum_to (advance (head3N25) line3G25) (by decide +kernel) (by decide +kernel)

theorem sub3G26I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 26 10
    (204684914279502339) (54909000502688074430959346564) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 26)
      P3G26I0.result)
      P3G26I1.result)
      P3G26I2.result)
      P3G26I3.result)
      P3G26I4.result)
      P3G26I5.result)
      P3G26I6.result)
      P3G26I7.result)
      P3G26I8.result)
      P3G26I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G26 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 26 (204684914279502339) (54909000502688074430959346564) :=
  sub3G26I10

theorem head3N27 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 27 (409137571377453479) (1482625506599310870020905778314) :=
  sum_to (advance (head3N26) line3G26) (by decide +kernel) (by decide +kernel)

theorem sub3G27I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 27 10
    (409625853242951559) (54908592936517684943455439147) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 27)
      P3G27I0.result)
      P3G27I1.result)
      P3G27I2.result)
      P3G27I3.result)
      P3G27I4.result)
      P3G27I5.result)
      P3G27I6.result)
      P3G27I7.result)
      P3G27I8.result)
      P3G27I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G27 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 27 (409625853242951559) (54908592936517684943455439147) :=
  sub3G27I10

theorem head3N28 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 28 (818763424620405038) (1537534099535828554964361217461) :=
  sum_to (advance (head3N27) line3G27) (by decide +kernel) (by decide +kernel)

theorem sub3G28I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 28 10
    (819791281369934699) (54908152431856942982202909966) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 28)
      P3G28I0.result)
      P3G28I1.result)
      P3G28I2.result)
      P3G28I3.result)
      P3G28I4.result)
      P3G28I5.result)
      P3G28I6.result)
      P3G28I7.result)
      P3G28I8.result)
      P3G28I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G28 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 28 (819791281369934699) (54908152431856942982202909966) :=
  sub3G28I10

theorem head3N29 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 29 (1638554705990339737) (1592442251967685497946564127427) :=
  sum_to (advance (head3N28) line3G28) (by decide +kernel) (by decide +kernel)

abbrev Rest3N29 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 29 (1638554705990339737) (1592442251967685497946564127427)
theorem close3N29 (h : Rest3N29) : Third :=
  stitch (by decide) head3N29 h

end
end VortexM2.Boxes
