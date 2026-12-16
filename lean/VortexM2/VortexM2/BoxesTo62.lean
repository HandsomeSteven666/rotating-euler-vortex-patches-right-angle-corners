import VortexM2.BoxesRemainder
import VortexM2.BoxesTo52
import VortexM2.BoxR2G52I0N10
import VortexM2.BoxR3G52I0N10
import VortexM2.BoxR2G53I0N10
import VortexM2.BoxR3G53I0N10
import VortexM2.BoxR2G54I0N10
import VortexM2.BoxR3G54I0N10
import VortexM2.BoxR2G55I0N10
import VortexM2.BoxR3G55I0N10
import VortexM2.BoxR2G56I0N10
import VortexM2.BoxR3G56I0N10
import VortexM2.BoxR2G57I0N10
import VortexM2.BoxR3G57I0N10
import VortexM2.BoxR2G58I0N10
import VortexM2.BoxR3G58I0N10
import VortexM2.BoxR2G59I0N10
import VortexM2.BoxR3G59I0N10
import VortexM2.BoxR2G60I0N10
import VortexM2.BoxR3G60I0N10
import VortexM2.BoxR2G61I0N10
import VortexM2.BoxR3G61I0N10
import VortexM2.BoxR2G61I10N10
import VortexM2.BoxR3G61I10N10
import VortexM2.BoxR2G61I20N10
import VortexM2.BoxR3G61I20N10
import VortexM2.BoxR2G61I30N10
import VortexM2.BoxR3G61I30N10
import VortexM2.BoxR2G61I40N10
import VortexM2.BoxR3G61I40N10
import VortexM2.BoxR2G61I50N10
import VortexM2.BoxR3G61I50N10
import VortexM2.BoxR2G61I60N10
import VortexM2.BoxR3G61I60N10
import VortexM2.BoxR2G61I70N10
import VortexM2.BoxR3G61I70N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

theorem sub2G52I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 52 10
    (16947832934041234207610507) (54129144407754933560603869696) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 52)
      P2G52I0.result)
      P2G52I1.result)
      P2G52I2.result)
      P2G52I3.result)
      P2G52I4.result)
      P2G52I5.result)
      P2G52I6.result)
      P2G52I7.result)
      P2G52I8.result)
      P2G52I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G52 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 52 (16947832934041234207610507) (54129144407754933560603869696) :=
  sub2G52I10

theorem head2N53 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 53 (33372473637825447049298407) (2902804216852866103058473341601) :=
  sum_to (advance (head2N52) line2G52) (by decide +kernel) (by decide +kernel)

theorem sub2G53I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 53 10
    (34614317639990278195248067) (53960207984147324163245448524) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 53)
      P2G53I0.result)
      P2G53I1.result)
      P2G53I2.result)
      P2G53I3.result)
      P2G53I4.result)
      P2G53I5.result)
      P2G53I6.result)
      P2G53I7.result)
      P2G53I8.result)
      P2G53I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G53 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 53 (34614317639990278195248067) (53960207984147324163245448524) :=
  sub2G53I10

theorem head2N54 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 54 (67986791277815725244546474) (2956764424837013427221718790125) :=
  sum_to (advance (head2N53) line2G53) (by decide +kernel) (by decide +kernel)

theorem sub2G54I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 54 10
    (70977100579625670384410686) (53723690960933300193466320336) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 54)
      P2G54I0.result)
      P2G54I1.result)
      P2G54I2.result)
      P2G54I3.result)
      P2G54I4.result)
      P2G54I5.result)
      P2G54I6.result)
      P2G54I7.result)
      P2G54I8.result)
      P2G54I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G54 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 54 (70977100579625670384410686) (53723690960933300193466320336) :=
  sub2G54I10

theorem head2N55 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 55 (138963891857441395628957160) (3010488115797946727415185110461) :=
  sum_to (advance (head2N54) line2G54) (by decide +kernel) (by decide +kernel)

theorem sub2G55I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 55 10
    (146281673440869913785958388) (53377086971831618370873527339) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 55)
      P2G55I0.result)
      P2G55I1.result)
      P2G55I2.result)
      P2G55I3.result)
      P2G55I4.result)
      P2G55I5.result)
      P2G55I6.result)
      P2G55I7.result)
      P2G55I8.result)
      P2G55I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G55 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 55 (146281673440869913785958388) (53377086971831618370873527339) :=
  sub2G55I10

theorem head2N56 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 56 (285245565298311309414915548) (3063865202769778345786058637800) :=
  sum_to (advance (head2N55) line2G55) (by decide +kernel) (by decide +kernel)

theorem sub2G56I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 56 10
    (303474085216547192164525660) (52843093996992957539296286389) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 56)
      P2G56I0.result)
      P2G56I1.result)
      P2G56I2.result)
      P2G56I3.result)
      P2G56I4.result)
      P2G56I5.result)
      P2G56I6.result)
      P2G56I7.result)
      P2G56I8.result)
      P2G56I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G56 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 56 (303474085216547192164525660) (52843093996992957539296286389) :=
  sub2G56I10

theorem head2N57 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 57 (588719650514858501579441208) (3116708296766771303325354924189) :=
  sum_to (advance (head2N56) line2G56) (by decide +kernel) (by decide +kernel)

theorem sub2G57I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 57 10
    (634977780382375964184294804) (51976977495853062320528384098) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 57)
      P2G57I0.result)
      P2G57I1.result)
      P2G57I2.result)
      P2G57I3.result)
      P2G57I4.result)
      P2G57I5.result)
      P2G57I6.result)
      P2G57I7.result)
      P2G57I8.result)
      P2G57I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G57 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 57 (634977780382375964184294804) (51976977495853062320528384098) :=
  sub2G57I10

theorem head2N58 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 58 (1223697430897234465763736012) (3168685274262624365645883308287) :=
  sum_to (advance (head2N57) line2G57) (by decide +kernel) (by decide +kernel)

theorem sub2G58I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 58 10
    (1343124699943659467414249347) (50501174756055802644924280250) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 58)
      P2G58I0.result)
      P2G58I1.result)
      P2G58I2.result)
      P2G58I3.result)
      P2G58I4.result)
      P2G58I5.result)
      P2G58I6.result)
      P2G58I7.result)
      P2G58I8.result)
      P2G58I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G58 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 58 (1343124699943659467414249347) (50501174756055802644924280250) :=
  sub2G58I10

theorem head2N59 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 59 (2566822130840893933177985359) (3219186449018680168290807588537) :=
  sum_to (advance (head2N58) line2G58) (by decide +kernel) (by decide +kernel)

theorem sub2G59I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 59 10
    (2878397016037744552685426728) (47874342128371006944701335880) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 59)
      P2G59I0.result)
      P2G59I1.result)
      P2G59I2.result)
      P2G59I3.result)
      P2G59I4.result)
      P2G59I5.result)
      P2G59I6.result)
      P2G59I7.result)
      P2G59I8.result)
      P2G59I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G59 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 59 (2878397016037744552685426728) (47874342128371006944701335880) :=
  sub2G59I10

theorem head2N60 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 60 (5445219146878638485863412087) (3267060791147051175235508924417) :=
  sum_to (advance (head2N59) line2G59) (by decide +kernel) (by decide +kernel)

theorem sub2G60I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 60 10
    (6250383732804436772703809164) (43037167404769250920431833711) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 60)
      P2G60I0.result)
      P2G60I1.result)
      P2G60I2.result)
      P2G60I3.result)
      P2G60I4.result)
      P2G60I5.result)
      P2G60I6.result)
      P2G60I7.result)
      P2G60I8.result)
      P2G60I9.result) (by decide +kernel) (by decide +kernel)

theorem line2G60 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 60 (6250383732804436772703809164) (43037167404769250920431833711) :=
  sub2G60I10

theorem head2N61 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 (11695602879683075258567221251) (3310097958551820426155940758128) :=
  sum_to (advance (head2N60) line2G60) (by decide +kernel) (by decide +kernel)

theorem sub2G61I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 10
    (1637208023461399665349187651) (6571292507065890856990111071) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61)
      P2G61I0.result)
      P2G61I1.result)
      P2G61I2.result)
      P2G61I3.result)
      P2G61I4.result)
      P2G61I5.result)
      P2G61I6.result)
      P2G61I7.result)
      P2G61I8.result)
      P2G61I9.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I20 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 20
    (3298157115919339607907914007) (12211245500191195349080709127) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I10)
      P2G61I10.result)
      P2G61I11.result)
      P2G61I12.result)
      P2G61I13.result)
      P2G61I14.result)
      P2G61I15.result)
      P2G61I16.result)
      P2G61I17.result)
      P2G61I18.result)
      P2G61I19.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I30 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 30
    (4980551827286726089861967855) (17099809368428623746775819067) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I20)
      P2G61I20.result)
      P2G61I21.result)
      P2G61I22.result)
      P2G61I23.result)
      P2G61I24.result)
      P2G61I25.result)
      P2G61I26.result)
      P2G61I27.result)
      P2G61I28.result)
      P2G61I29.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I40 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 40
    (6682367607379580436798759953) (21369728546928137217664538583) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I30)
      P2G61I30.result)
      P2G61I31.result)
      P2G61I32.result)
      P2G61I33.result)
      P2G61I34.result)
      P2G61I35.result)
      P2G61I36.result)
      P2G61I37.result)
      P2G61I38.result)
      P2G61I39.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I50 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 50
    (8401797568061439074902233183) (25121730179942473012780104274) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I40)
      P2G61I40.result)
      P2G61I41.result)
      P2G61I42.result)
      P2G61I43.result)
      P2G61I44.result)
      P2G61I45.result)
      P2G61I46.result)
      P2G61I47.result)
      P2G61I48.result)
      P2G61I49.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I60 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 60
    (10137214123785012277585734019) (28434057503481123538217922142) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I50)
      P2G61I50.result)
      P2G61I51.result)
      P2G61I52.result)
      P2G61I53.result)
      P2G61I54.result)
      P2G61I55.result)
      P2G61I56.result)
      P2G61I57.result)
      P2G61I58.result)
      P2G61I59.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I70 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 70
    (11887140490589403398439181423) (31368699922419682044683718890) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I60)
      P2G61I60.result)
      P2G61I61.result)
      P2G61I62.result)
      P2G61I63.result)
      P2G61I64.result)
      P2G61I65.result)
      P2G61I66.result)
      P2G61I67.result)
      P2G61I68.result)
      P2G61I69.result) (by decide +kernel) (by decide +kernel)

theorem sub2G61I80 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 80
    (13650228944614987870851119198) (33975604385375392369940395859) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G61I70)
      P2G61I70.result)
      P2G61I71.result)
      P2G61I72.result)
      P2G61I73.result)
      P2G61I74.result)
      P2G61I75.result)
      P2G61I76.result)
      P2G61I77.result)
      P2G61I78.result)
      P2G61I79.result) (by decide +kernel) (by decide +kernel)

theorem line2G61 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 61 (13650228944614987870851119198) (33975604385375392369940395859) :=
  sub2G61I80

theorem head2N62 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 (25345831824298063129418340449) (3344073562937195818525881153987) :=
  sum_to (advance (head2N61) line2G61) (by decide +kernel) (by decide +kernel)

abbrev Rest2N62 := Pending (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2 62 (25345831824298063129418340449) (3344073562937195818525881153987)
theorem close2N62 (h : Rest2N62) : Second :=
  stitch (by decide) head2N62 h

theorem sub3G52I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 52 10
    (14388558350830178185029440) (54837251090120999499809229686) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 52)
      P3G52I0.result)
      P3G52I1.result)
      P3G52I2.result)
      P3G52I3.result)
      P3G52I4.result)
      P3G52I5.result)
      P3G52I6.result)
      P3G52I7.result)
      P3G52I8.result)
      P3G52I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G52 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 52 (14388558350830178185029440) (54837251090120999499809229686) :=
  sub3G52I10

theorem head3N53 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 53 (28651920652026100314848395) (2909815934062381162975606142808) :=
  sum_to (advance (head3N52) line3G52) (by decide +kernel) (by decide +kernel)

theorem sub3G53I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 53 10
    (28944979012053505118968330) (54812877991283513147057510493) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 53)
      P3G53I0.result)
      P3G53I1.result)
      P3G53I2.result)
      P3G53I3.result)
      P3G53I4.result)
      P3G53I5.result)
      P3G53I6.result)
      P3G53I7.result)
      P3G53I8.result)
      P3G53I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G53 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 53 (28944979012053505118968330) (54812877991283513147057510493) :=
  sub3G53I10

theorem head3N54 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 54 (57596899664079605433816725) (2964628812053664676122663653301) :=
  sum_to (advance (head3N53) line3G53) (by decide +kernel) (by decide +kernel)

theorem sub3G54I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 54 10
    (58295822779860555429468253) (54772097513064340878852808275) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 54)
      P3G54I0.result)
      P3G54I1.result)
      P3G54I2.result)
      P3G54I3.result)
      P3G54I4.result)
      P3G54I5.result)
      P3G54I6.result)
      P3G54I7.result)
      P3G54I8.result)
      P3G54I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G54 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 54 (58295822779860555429468253) (54772097513064340878852808275) :=
  sub3G54I10

theorem head3N55 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 55 (115892722443940160863284978) (3019400909566729017001516461576) :=
  sum_to (advance (head3N54) line3G54) (by decide +kernel) (by decide +kernel)

theorem sub3G55I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 55 10
    (117600463491380830749033335) (54700217697909226275944595455) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 55)
      P3G55I0.result)
      P3G55I1.result)
      P3G55I2.result)
      P3G55I3.result)
      P3G55I4.result)
      P3G55I5.result)
      P3G55I6.result)
      P3G55I7.result)
      P3G55I8.result)
      P3G55I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G55 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 55 (117600463491380830749033335) (54700217697909226275944595455) :=
  sub3G55I10

theorem head3N56 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 56 (233493185935320991612318313) (3074101127264638243277461057031) :=
  sum_to (advance (head3N55) line3G55) (by decide +kernel) (by decide +kernel)

theorem sub3G56I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 56 10
    (237798088329378411696828389) (54568226536451277717795232637) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 56)
      P3G56I0.result)
      P3G56I1.result)
      P3G56I2.result)
      P3G56I3.result)
      P3G56I4.result)
      P3G56I5.result)
      P3G56I6.result)
      P3G56I7.result)
      P3G56I8.result)
      P3G56I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G56 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 56 (237798088329378411696828389) (54568226536451277717795232637) :=
  sub3G56I10

theorem head3N57 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 57 (471291274264699403309146702) (3128669353801089520995256289668) :=
  sum_to (advance (head3N56) line3G56) (by decide +kernel) (by decide +kernel)

theorem sub3G57I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 57 10
    (482575032099116530198631335) (54318319106380489486634159883) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 57)
      P3G57I0.result)
      P3G57I1.result)
      P3G57I2.result)
      P3G57I3.result)
      P3G57I4.result)
      P3G57I5.result)
      P3G57I6.result)
      P3G57I7.result)
      P3G57I8.result)
      P3G57I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G57 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 57 (482575032099116530198631335) (54318319106380489486634159883) :=
  sub3G57I10

theorem head3N58 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 58 (953866306363815933507778037) (3182987672907470010481890449551) :=
  sum_to (advance (head3N57) line3G57) (by decide +kernel) (by decide +kernel)

theorem sub3G58I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 58 10
    (984834994195628132054895939) (53834263776310088688208839007) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 58)
      P3G58I0.result)
      P3G58I1.result)
      P3G58I2.result)
      P3G58I3.result)
      P3G58I4.result)
      P3G58I5.result)
      P3G58I6.result)
      P3G58I7.result)
      P3G58I8.result)
      P3G58I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G58 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 58 (984834994195628132054895939) (53834263776310088688208839007) :=
  sub3G58I10

theorem head3N59 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 59 (1938701300559444065562673976) (3236821936683780099170099288558) :=
  sum_to (advance (head3N58) line3G58) (by decide +kernel) (by decide +kernel)

theorem sub3G59I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 59 10
    (2027964213569923976518819764) (52879708617308702584502188233) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 59)
      P3G59I0.result)
      P3G59I1.result)
      P3G59I2.result)
      P3G59I3.result)
      P3G59I4.result)
      P3G59I5.result)
      P3G59I6.result)
      P3G59I7.result)
      P3G59I8.result)
      P3G59I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G59 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 59 (2027964213569923976518819764) (52879708617308702584502188233) :=
  sub3G59I10

theorem head3N60 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 60 (3966665514129368042081493740) (3289701645301088801754601476791) :=
  sum_to (advance (head3N59) line3G59) (by decide +kernel) (by decide +kernel)

theorem sub3G60I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 60 10
    (4235432973182213526350022925) (50966657534672062955286306518) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 60)
      P3G60I0.result)
      P3G60I1.result)
      P3G60I2.result)
      P3G60I3.result)
      P3G60I4.result)
      P3G60I5.result)
      P3G60I6.result)
      P3G60I7.result)
      P3G60I8.result)
      P3G60I9.result) (by decide +kernel) (by decide +kernel)

theorem line3G60 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 60 (4235432973182213526350022925) (50966657534672062955286306518) :=
  sub3G60I10

theorem head3N61 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 (8202098487311581568431516665) (3340668302835760864709887783309) :=
  sum_to (advance (head3N60) line3G60) (by decide +kernel) (by decide +kernel)

theorem sub3G61I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 10
    (1090884287388012447818995274) (8351246843991896258824712887) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61)
      P3G61I0.result)
      P3G61I1.result)
      P3G61I2.result)
      P3G61I3.result)
      P3G61I4.result)
      P3G61I5.result)
      P3G61I6.result)
      P3G61I7.result)
      P3G61I8.result)
      P3G61I9.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I20 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 20
    (2193422670794160767466730943) (15718888846778758787427238675) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I10)
      P3G61I10.result)
      P3G61I11.result)
      P3G61I12.result)
      P3G61I13.result)
      P3G61I14.result)
      P3G61I15.result)
      P3G61I16.result)
      P3G61I17.result)
      P3G61I18.result)
      P3G61I19.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I30 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 30
    (3307176009456251064214825017) (22290329301084124703162004882) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I20)
      P3G61I20.result)
      P3G61I21.result)
      P3G61I22.result)
      P3G61I23.result)
      P3G61I24.result)
      P3G61I25.result)
      P3G61I26.result)
      P3G61I27.result)
      P3G61I28.result)
      P3G61I29.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I40 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 40
    (4431753089918477957552266235) (28203944840557144681815279924) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I30)
      P3G61I30.result)
      P3G61I31.result)
      P3G61I32.result)
      P3G61I33.result)
      P3G61I34.result)
      P3G61I35.result)
      P3G61I36.result)
      P3G61I37.result)
      P3G61I38.result)
      P3G61I39.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I50 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 50
    (5566800392588216549164980362) (33564826640429657197464933047) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I40)
      P3G61I40.result)
      P3G61I41.result)
      P3G61I42.result)
      P3G61I43.result)
      P3G61I44.result)
      P3G61I45.result)
      P3G61I46.result)
      P3G61I47.result)
      P3G61I48.result)
      P3G61I49.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I60 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 60
    (6711994786217611492663934367) (38454670801109412578345305612) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I50)
      P3G61I50.result)
      P3G61I51.result)
      P3G61I52.result)
      P3G61I53.result)
      P3G61I54.result)
      P3G61I55.result)
      P3G61I56.result)
      P3G61I57.result)
      P3G61I58.result)
      P3G61I59.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I70 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 70
    (7867038154321298880997007025) (42938247882275673597306338169) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I60)
      P3G61I60.result)
      P3G61I61.result)
      P3G61I62.result)
      P3G61I63.result)
      P3G61I64.result)
      P3G61I65.result)
      P3G61I66.result)
      P3G61I67.result)
      P3G61I68.result)
      P3G61I69.result) (by decide +kernel) (by decide +kernel)

theorem sub3G61I80 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 80
    (9031653341704479938831334666) (47067779994370145892216287651) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G61I70)
      P3G61I70.result)
      P3G61I71.result)
      P3G61I72.result)
      P3G61I73.result)
      P3G61I74.result)
      P3G61I75.result)
      P3G61I76.result)
      P3G61I77.result)
      P3G61I78.result)
      P3G61I79.result) (by decide +kernel) (by decide +kernel)

theorem line3G61 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 61 (9031653341704479938831334666) (47067779994370145892216287651) :=
  sub3G61I80

theorem head3N62 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 (17233751829016061507262851331) (3387736082830131010602104070960) :=
  sum_to (advance (head3N61) line3G61) (by decide +kernel) (by decide +kernel)

abbrev Rest3N62 := Pending (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3 62 (17233751829016061507262851331) (3387736082830131010602104070960)
theorem close3N62 (h : Rest3N62) : Third :=
  stitch (by decide) head3N62 h

end
end VortexM2.Boxes
