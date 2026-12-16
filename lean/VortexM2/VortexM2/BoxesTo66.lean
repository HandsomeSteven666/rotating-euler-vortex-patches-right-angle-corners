import VortexM2.BoxesRemainder
import VortexM2.BoxesTo62
import VortexM2.BoxR2G62I0N10
import VortexM2.BoxR3G62I0N10
import VortexM2.BoxR2G62I10N10
import VortexM2.BoxR3G62I10N10
import VortexM2.BoxR2G62I20N10
import VortexM2.BoxR3G62I20N10
import VortexM2.BoxR2G62I30N10
import VortexM2.BoxR3G62I30N10
import VortexM2.BoxR2G62I40N10
import VortexM2.BoxR3G62I40N10
import VortexM2.BoxR2G62I50N10
import VortexM2.BoxR3G62I50N10
import VortexM2.BoxR2G62I60N10
import VortexM2.BoxR3G62I60N10
import VortexM2.BoxR2G62I70N10
import VortexM2.BoxR3G62I70N10
import VortexM2.BoxR2G63I0N10
import VortexM2.BoxR3G63I0N10
import VortexM2.BoxR2G63I10N10
import VortexM2.BoxR3G63I10N10
import VortexM2.BoxR2G63I20N10
import VortexM2.BoxR3G63I20N10
import VortexM2.BoxR2G63I30N10
import VortexM2.BoxR3G63I30N10
import VortexM2.BoxR2G63I40N10
import VortexM2.BoxR3G63I40N10
import VortexM2.BoxR2G63I50N10
import VortexM2.BoxR3G63I50N10
import VortexM2.BoxR2G63I60N10
import VortexM2.BoxR3G63I60N10
import VortexM2.BoxR2G63I70N10
import VortexM2.BoxR3G63I70N10
import VortexM2.BoxR2G64I0N10
import VortexM2.BoxR3G64I0N10
import VortexM2.BoxR2G64I10N10
import VortexM2.BoxR3G64I10N10
import VortexM2.BoxR2G64I20N10
import VortexM2.BoxR3G64I20N10
import VortexM2.BoxR2G64I30N10
import VortexM2.BoxR3G64I30N10
import VortexM2.BoxR2G64I40N10
import VortexM2.BoxR3G64I40N10
import VortexM2.BoxR2G64I50N10
import VortexM2.BoxR3G64I50N10
import VortexM2.BoxR2G64I60N10
import VortexM2.BoxR3G64I60N10
import VortexM2.BoxR2G64I70N10
import VortexM2.BoxR3G64I70N10
import VortexM2.BoxR2G65I0N10
import VortexM2.BoxR3G65I0N10
import VortexM2.BoxR2G65I10N10
import VortexM2.BoxR3G65I10N10
import VortexM2.BoxR2G65I20N10
import VortexM2.BoxR3G65I20N10
import VortexM2.BoxR2G65I30N10
import VortexM2.BoxR3G65I30N10
import VortexM2.BoxR2G65I40N10
import VortexM2.BoxR3G65I40N10

namespace VortexM2.Boxes
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

theorem sub2G62I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 10
    (3560819198528426808881424064) (4386909459960879497375593106) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62)
      P2G62I0.result)
      P2G62I1.result)
      P2G62I2.result)
      P2G62I3.result)
      P2G62I4.result)
      P2G62I5.result)
      P2G62I6.result)
      P2G62I7.result)
      P2G62I8.result)
      P2G62I9.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I20 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 20
    (7160676619416342393546514937) (7870323979887760681162958797) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I10)
      P2G62I10.result)
      P2G62I11.result)
      P2G62I12.result)
      P2G62I13.result)
      P2G62I14.result)
      P2G62I15.result)
      P2G62I16.result)
      P2G62I17.result)
      P2G62I18.result)
      P2G62I19.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I30 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 30
    (10792074806524095245470094048) (10629223605595442425257424785) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I20)
      P2G62I20.result)
      P2G62I21.result)
      P2G62I22.result)
      P2G62I23.result)
      P2G62I24.result)
      P2G62I25.result)
      P2G62I26.result)
      P2G62I27.result)
      P2G62I28.result)
      P2G62I29.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I40 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 40
    (14448556277812358819896519666) (12795640657643429559157808150) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I30)
      P2G62I30.result)
      P2G62I31.result)
      P2G62I32.result)
      P2G62I33.result)
      P2G62I34.result)
      P2G62I35.result)
      P2G62I36.result)
      P2G62I37.result)
      P2G62I38.result)
      P2G62I39.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I50 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 50
    (18124535664351677344798295469) (14469732331546753431974483313) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I40)
      P2G62I40.result)
      P2G62I41.result)
      P2G62I42.result)
      P2G62I43.result)
      P2G62I44.result)
      P2G62I45.result)
      P2G62I46.result)
      P2G62I47.result)
      P2G62I48.result)
      P2G62I49.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I60 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 60
    (21815170904841546391832745206) (15729245134059269561363614530) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I50)
      P2G62I50.result)
      P2G62I51.result)
      P2G62I52.result)
      P2G62I53.result)
      P2G62I54.result)
      P2G62I55.result)
      P2G62I56.result)
      P2G62I57.result)
      P2G62I58.result)
      P2G62I59.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I70 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 70
    (25516260774802112672007143706) (16635703766090485333658812761) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I60)
      P2G62I60.result)
      P2G62I61.result)
      P2G62I62.result)
      P2G62I63.result)
      P2G62I64.result)
      P2G62I65.result)
      P2G62I66.result)
      P2G62I67.result)
      P2G62I68.result)
      P2G62I69.result) (by decide +kernel) (by decide +kernel)

theorem sub2G62I80 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 80
    (29224160990498872712034787629) (17238598201976764979063731703) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G62I70)
      P2G62I70.result)
      P2G62I71.result)
      P2G62I72.result)
      P2G62I73.result)
      P2G62I74.result)
      P2G62I75.result)
      P2G62I76.result)
      P2G62I77.result)
      P2G62I78.result)
      P2G62I79.result) (by decide +kernel) (by decide +kernel)

theorem line2G62 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 62 (29224160990498872712034787629) (17238598201976764979063731703) :=
  sub2G62I80

theorem head2N63 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 (54569992814796935841453128078) (3361312161139172583504944885690) :=
  sum_to (advance (head2N62) line2G62) (by decide +kernel) (by decide +kernel)

theorem sub2G63I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 10
    (7424028008958583494655641015) (449545481829231664896778949) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63)
      P2G63I0.result)
      P2G63I1.result)
      P2G63I2.result)
      P2G63I3.result)
      P2G63I4.result)
      P2G63I5.result)
      P2G63I6.result)
      P2G63I7.result)
      P2G63I8.result)
      P2G63I9.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I20 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 20
    (14842652937517306198739074611) (86549044041539009485796140) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I10)
      P2G63I10.result)
      P2G63I11.result)
      P2G63I12.result)
      P2G63I13.result)
      P2G63I14.result)
      P2G63I15.result)
      P2G63I16.result)
      P2G63I17.result)
      P2G63I18.result)
      P2G63I19.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I30 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 30
    (22240764535242892800477059748) (-914134310587741389577536528) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I20)
      P2G63I20.result)
      P2G63I21.result)
      P2G63I22.result)
      P2G63I23.result)
      P2G63I24.result)
      P2G63I25.result)
      P2G63I26.result)
      P2G63I27.result)
      P2G63I28.result)
      P2G63I29.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I40 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 40
    (29607387348758907842999839914) (-2424796925443932824628153947) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I30)
      P2G63I30.result)
      P2G63I31.result)
      P2G63I32.result)
      P2G63I33.result)
      P2G63I34.result)
      P2G63I35.result)
      P2G63I36.result)
      P2G63I37.result)
      P2G63I38.result)
      P2G63I39.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I50 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 50
    (36934751005159523320254054261) (-4349718675116179706613374365) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I40)
      P2G63I40.result)
      P2G63I41.result)
      P2G63I42.result)
      P2G63I43.result)
      P2G63I44.result)
      P2G63I45.result)
      P2G63I46.result)
      P2G63I47.result)
      P2G63I48.result)
      P2G63I49.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I60 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 60
    (44217562160551808069548871752) (-6615612334782416548671464986) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I50)
      P2G63I50.result)
      P2G63I51.result)
      P2G63I52.result)
      P2G63I53.result)
      P2G63I54.result)
      P2G63I55.result)
      P2G63I56.result)
      P2G63I57.result)
      P2G63I58.result)
      P2G63I59.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I70 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 70
    (51452433297543343168658966007) (-9165356061931308388308950055) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I60)
      P2G63I60.result)
      P2G63I61.result)
      P2G63I62.result)
      P2G63I63.result)
      P2G63I64.result)
      P2G63I65.result)
      P2G63I66.result)
      P2G63I67.result)
      P2G63I68.result)
      P2G63I69.result) (by decide +kernel) (by decide +kernel)

theorem sub2G63I80 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 80
    (58637434955634015860172208557) (-11953743911902931278912026014) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G63I70)
      P2G63I70.result)
      P2G63I71.result)
      P2G63I72.result)
      P2G63I73.result)
      P2G63I74.result)
      P2G63I75.result)
      P2G63I76.result)
      P2G63I77.result)
      P2G63I78.result)
      P2G63I79.result) (by decide +kernel) (by decide +kernel)

theorem line2G63 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 63 (58637434955634015860172208557) (-11953743911902931278912026014) :=
  sub2G63I80

theorem head2N64 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 (113207427770430951701625336635) (3349358417227269652226032859676) :=
  sum_to (advance (head2N63) line2G63) (by decide +kernel) (by decide +kernel)

theorem sub2G64I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 10
    (14217942701277042323181313384) (-6154538946017110474522191548) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64)
      P2G64I0.result)
      P2G64I1.result)
      P2G64I2.result)
      P2G64I3.result)
      P2G64I4.result)
      P2G64I5.result)
      P2G64I6.result)
      P2G64I7.result)
      P2G64I8.result)
      P2G64I9.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I20 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 20
    (28236168354042997598443773276) (-12908707212102084126520838518) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I10)
      P2G64I10.result)
      P2G64I11.result)
      P2G64I12.result)
      P2G64I13.result)
      P2G64I14.result)
      P2G64I15.result)
      P2G64I16.result)
      P2G64I17.result)
      P2G64I18.result)
      P2G64I19.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I30 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 30
    (42064504856582522654155939521) (-20114577801108891510625294677) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I20)
      P2G64I20.result)
      P2G64I21.result)
      P2G64I22.result)
      P2G64I23.result)
      P2G64I24.result)
      P2G64I25.result)
      P2G64I26.result)
      P2G64I27.result)
      P2G64I28.result)
      P2G64I29.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I40 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 40
    (55716668920790146034310594523) (-27667777079350969660052146407) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I30)
      P2G64I30.result)
      P2G64I31.result)
      P2G64I32.result)
      P2G64I33.result)
      P2G64I34.result)
      P2G64I35.result)
      P2G64I36.result)
      P2G64I37.result)
      P2G64I38.result)
      P2G64I39.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I50 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 50
    (69208071599326573541299688199) (-35492546506105504088347060502) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I40)
      P2G64I40.result)
      P2G64I41.result)
      P2G64I42.result)
      P2G64I43.result)
      P2G64I44.result)
      P2G64I45.result)
      P2G64I46.result)
      P2G64I47.result)
      P2G64I48.result)
      P2G64I49.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I60 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 60
    (82554555585983679071581266411) (-43532522595137816828275067104) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I50)
      P2G64I50.result)
      P2G64I51.result)
      P2G64I52.result)
      P2G64I53.result)
      P2G64I54.result)
      P2G64I55.result)
      P2G64I56.result)
      P2G64I57.result)
      P2G64I58.result)
      P2G64I59.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I70 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 70
    (95771696248716589474899853239) (-51744834042324648360602264394) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I60)
      P2G64I60.result)
      P2G64I61.result)
      P2G64I62.result)
      P2G64I63.result)
      P2G64I64.result)
      P2G64I65.result)
      P2G64I66.result)
      P2G64I67.result)
      P2G64I68.result)
      P2G64I69.result) (by decide +kernel) (by decide +kernel)

theorem sub2G64I80 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 80
    (108874441763662722264171245328) (-60096202775684496275816689749) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G64I70)
      P2G64I70.result)
      P2G64I71.result)
      P2G64I72.result)
      P2G64I73.result)
      P2G64I74.result)
      P2G64I75.result)
      P2G64I76.result)
      P2G64I77.result)
      P2G64I78.result)
      P2G64I79.result) (by decide +kernel) (by decide +kernel)

theorem line2G64 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 64 (108874441763662722264171245328) (-60096202775684496275816689749) :=
  sub2G64I80

theorem head2N65 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 (222081869534093673965796581963) (3289262214451585155950216169927) :=
  sum_to (advance (head2N64) line2G64) (by decide +kernel) (by decide +kernel)

theorem sub2G65I10 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 10
    (23683570494101282748255833209) (-15529948230282868386150155387) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65)
      P2G65I0.result)
      P2G65I1.result)
      P2G65I2.result)
      P2G65I3.result)
      P2G65I4.result)
      P2G65I5.result)
      P2G65I6.result)
      P2G65I7.result)
      P2G65I8.result)
      P2G65I9.result) (by decide +kernel) (by decide +kernel)

theorem sub2G65I20 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 20
    (47111553798519329665524394739) (-31318271035687795354631995580) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G65I10)
      P2G65I10.result)
      P2G65I11.result)
      P2G65I12.result)
      P2G65I13.result)
      P2G65I14.result)
      P2G65I15.result)
      P2G65I16.result)
      P2G65I17.result)
      P2G65I18.result)
      P2G65I19.result) (by decide +kernel) (by decide +kernel)

theorem sub2G65I30 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 30
    (70355202588538914128395178990) (-47278320351648906137808770313) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G65I20)
      P2G65I20.result)
      P2G65I21.result)
      P2G65I22.result)
      P2G65I23.result)
      P2G65I24.result)
      P2G65I25.result)
      P2G65I26.result)
      P2G65I27.result)
      P2G65I28.result)
      P2G65I29.result) (by decide +kernel) (by decide +kernel)

theorem sub2G65I40 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 40
    (93479470750300722023998031290) (-63343620547984552351255194586) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G65I30)
      P2G65I30.result)
      P2G65I31.result)
      P2G65I32.result)
      P2G65I33.result)
      P2G65I34.result)
      P2G65I35.result)
      P2G65I36.result)
      P2G65I37.result)
      P2G65I38.result)
      P2G65I39.result) (by decide +kernel) (by decide +kernel)

theorem sub2G65I50 : Partial (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 50
    (116545097469033745833344914606) (-79458999175090459683700574424) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub2G65I40)
      P2G65I40.result)
      P2G65I41.result)
      P2G65I42.result)
      P2G65I43.result)
      P2G65I44.result)
      P2G65I45.result)
      P2G65I46.result)
      P2G65I47.result)
      P2G65I48.result)
      P2G65I49.result) (by decide +kernel) (by decide +kernel)

theorem line2G65 : Interval (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 65 (116545097469033745833344914606) (-79458999175090459683700574424) :=
  sub2G65I50

theorem head2N66 : Head (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) 66 (338626967003127419799141496569) (3209803215276494696266515595503) :=
  sum_to (advance (head2N65) line2G65) (by decide +kernel) (by decide +kernel)

theorem close2N66 : Second := done head2N66

theorem sub3G62I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 10
    (2356923942268838893112827334) (7360488836100665520349750992) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62)
      P3G62I0.result)
      P3G62I1.result)
      P3G62I2.result)
      P3G62I3.result)
      P3G62I4.result)
      P3G62I5.result)
      P3G62I6.result)
      P3G62I7.result)
      P3G62I8.result)
      P3G62I9.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I20 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 20
    (4749211937347494579714095449) (13731329106221179477795265751) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I10)
      P3G62I10.result)
      P3G62I11.result)
      P3G62I12.result)
      P3G62I13.result)
      P3G62I14.result)
      P3G62I15.result)
      P3G62I16.result)
      P3G62I17.result)
      P3G62I18.result)
      P3G62I19.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I30 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 30
    (7175154336738604365059357881) (19300178757775840622532687265) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I20)
      P3G62I20.result)
      P3G62I21.result)
      P3G62I22.result)
      P3G62I23.result)
      P3G62I24.result)
      P3G62I25.result)
      P3G62I26.result)
      P3G62I27.result)
      P3G62I28.result)
      P3G62I29.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I40 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 40
    (9633194127829832473951114894) (24205679880623085344200408268) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I30)
      P3G62I30.result)
      P3G62I31.result)
      P3G62I32.result)
      P3G62I33.result)
      P3G62I34.result)
      P3G62I35.result)
      P3G62I36.result)
      P3G62I37.result)
      P3G62I38.result)
      P3G62I39.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I50 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 50
    (12121899589435607966843606757) (28553193215029995861962304830) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I40)
      P3G62I40.result)
      P3G62I41.result)
      P3G62I42.result)
      P3G62I43.result)
      P3G62I44.result)
      P3G62I45.result)
      P3G62I46.result)
      P3G62I47.result)
      P3G62I48.result)
      P3G62I49.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I60 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 60
    (14639944387640023090064509508) (32424684492671395473025063541) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I50)
      P3G62I50.result)
      P3G62I51.result)
      P3G62I52.result)
      P3G62I53.result)
      P3G62I54.result)
      P3G62I55.result)
      P3G62I56.result)
      P3G62I57.result)
      P3G62I58.result)
      P3G62I59.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I70 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 70
    (17186092608133113868153466030) (35885191467440038855789078934) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I60)
      P3G62I60.result)
      P3G62I61.result)
      P3G62I62.result)
      P3G62I63.result)
      P3G62I64.result)
      P3G62I65.result)
      P3G62I66.result)
      P3G62I67.result)
      P3G62I68.result)
      P3G62I69.result) (by decide +kernel) (by decide +kernel)

theorem sub3G62I80 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 80
    (19759187183272704159924705129) (38987199435471746469078278789) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G62I70)
      P3G62I70.result)
      P3G62I71.result)
      P3G62I72.result)
      P3G62I73.result)
      P3G62I74.result)
      P3G62I75.result)
      P3G62I76.result)
      P3G62I77.result)
      P3G62I78.result)
      P3G62I79.result) (by decide +kernel) (by decide +kernel)

theorem line3G62 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 62 (19759187183272704159924705129) (38987199435471746469078278789) :=
  sub3G62I80

theorem head3N63 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 (36992939012288765667187556460) (3426723282265602757071182349749) :=
  sum_to (advance (head3N62) line3G62) (by decide +kernel) (by decide +kernel)

theorem sub3G63I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 10
    (5222740930841491838260162472) (5293105587930359354867181544) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63)
      P3G63I0.result)
      P3G63I1.result)
      P3G63I2.result)
      P3G63I3.result)
      P3G63I4.result)
      P3G63I5.result)
      P3G63I6.result)
      P3G63I7.result)
      P3G63I8.result)
      P3G63I9.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I20 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 20
    (10540992428800748315937913518) (9581769856628411757877194990) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I10)
      P3G63I10.result)
      P3G63I11.result)
      P3G63I12.result)
      P3G63I13.result)
      P3G63I14.result)
      P3G63I15.result)
      P3G63I16.result)
      P3G63I17.result)
      P3G63I18.result)
      P3G63I19.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I30 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 30
    (15947589809808341261205639870) (13055549373175804520806585711) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I20)
      P3G63I20.result)
      P3G63I21.result)
      P3G63I22.result)
      P3G63I23.result)
      P3G63I24.result)
      P3G63I25.result)
      P3G63I26.result)
      P3G63I27.result)
      P3G63I28.result)
      P3G63I29.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I40 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 40
    (21436059622907074690678756467) (15854885549347848013058787709) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I30)
      P3G63I30.result)
      P3G63I31.result)
      P3G63I32.result)
      P3G63I33.result)
      P3G63I34.result)
      P3G63I35.result)
      P3G63I36.result)
      P3G63I37.result)
      P3G63I38.result)
      P3G63I39.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I50 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 50
    (27000520566047204923568982197) (18086841466194175080509485691) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I40)
      P3G63I40.result)
      P3G63I41.result)
      P3G63I42.result)
      P3G63I43.result)
      P3G63I44.result)
      P3G63I45.result)
      P3G63I46.result)
      P3G63I47.result)
      P3G63I48.result)
      P3G63I49.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I60 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 60
    (32635605939864042866458768433) (19834992510759996477847344618) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I50)
      P3G63I50.result)
      P3G63I51.result)
      P3G63I52.result)
      P3G63I53.result)
      P3G63I54.result)
      P3G63I55.result)
      P3G63I56.result)
      P3G63I57.result)
      P3G63I58.result)
      P3G63I59.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I70 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 70
    (38336401074508380465426127687) (21165898677816606628480320209) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I60)
      P3G63I60.result)
      P3G63I61.result)
      P3G63I62.result)
      P3G63I63.result)
      P3G63I64.result)
      P3G63I65.result)
      P3G63I66.result)
      P3G63I67.result)
      P3G63I68.result)
      P3G63I69.result) (by decide +kernel) (by decide +kernel)

theorem sub3G63I80 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 80
    (44098391620796144420527662679) (22133485801258964942111513050) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G63I70)
      P3G63I70.result)
      P3G63I71.result)
      P3G63I72.result)
      P3G63I73.result)
      P3G63I74.result)
      P3G63I75.result)
      P3G63I76.result)
      P3G63I77.result)
      P3G63I78.result)
      P3G63I79.result) (by decide +kernel) (by decide +kernel)

theorem line3G63 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 63 (44098391620796144420527662679) (22133485801258964942111513050) :=
  sub3G63I80

theorem head3N64 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 (81091330633084910087715219139) (3448856768066861722013293862799) :=
  sum_to (advance (head3N63) line3G63) (by decide +kernel) (by decide +kernel)

theorem sub3G64I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 10
    (11691256617225287067882705147) (1015192546635328809821229785) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64)
      P3G64I0.result)
      P3G64I1.result)
      P3G64I2.result)
      P3G64I3.result)
      P3G64I4.result)
      P3G64I5.result)
      P3G64I6.result)
      P3G64I7.result)
      P3G64I8.result)
      P3G64I9.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I20 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 20
    (23581369445975763197910187819) (1022163924743608863912345614) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I10)
      P3G64I10.result)
      P3G64I11.result)
      P3G64I12.result)
      P3G64I13.result)
      P3G64I14.result)
      P3G64I15.result)
      P3G64I16.result)
      P3G64I17.result)
      P3G64I18.result)
      P3G64I19.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I30 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 30
    (35644899670363704446069100555) (219640612451905652435776601) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I20)
      P3G64I20.result)
      P3G64I21.result)
      P3G64I22.result)
      P3G64I23.result)
      P3G64I24.result)
      P3G64I25.result)
      P3G64I26.result)
      P3G64I27.result)
      P3G64I28.result)
      P3G64I29.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I40 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 40
    (47859830854421327570135789288) (-1243540440347157157240003776) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I30)
      P3G64I30.result)
      P3G64I31.result)
      P3G64I32.result)
      P3G64I33.result)
      P3G64I34.result)
      P3G64I35.result)
      P3G64I36.result)
      P3G64I37.result)
      P3G64I38.result)
      P3G64I39.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I50 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 50
    (60206973391465991313548262868) (-3252541425465111177597001747) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I40)
      P3G64I40.result)
      P3G64I41.result)
      P3G64I42.result)
      P3G64I43.result)
      P3G64I44.result)
      P3G64I45.result)
      P3G64I46.result)
      P3G64I47.result)
      P3G64I48.result)
      P3G64I49.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I60 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 60
    (72669485257041889617540158576) (-5716492534978264316241509660) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I50)
      P3G64I50.result)
      P3G64I51.result)
      P3G64I52.result)
      P3G64I53.result)
      P3G64I54.result)
      P3G64I55.result)
      P3G64I56.result)
      P3G64I57.result)
      P3G64I58.result)
      P3G64I59.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I70 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 70
    (85232480989816441746014948379) (-8561890635291437935111811978) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I60)
      P3G64I60.result)
      P3G64I61.result)
      P3G64I62.result)
      P3G64I63.result)
      P3G64I64.result)
      P3G64I65.result)
      P3G64I66.result)
      P3G64I67.result)
      P3G64I68.result)
      P3G64I69.result) (by decide +kernel) (by decide +kernel)

theorem sub3G64I80 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 80
    (97882708977739255838220874495) (-11728098476307812057741409187) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G64I70)
      P3G64I70.result)
      P3G64I71.result)
      P3G64I72.result)
      P3G64I73.result)
      P3G64I74.result)
      P3G64I75.result)
      P3G64I76.result)
      P3G64I77.result)
      P3G64I78.result)
      P3G64I79.result) (by decide +kernel) (by decide +kernel)

theorem line3G64 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 64 (97882708977739255838220874495) (-11728098476307812057741409187) :=
  sub3G64I80

theorem head3N65 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 (178974039610824165925936093634) (3437128669590553909955552453612) :=
  sum_to (advance (head3N64) line3G64) (by decide +kernel) (by decide +kernel)

theorem sub3G65I10 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 10
    (23293074256592072101078808374) (-6448745742812871184175578546) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (empty (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65)
      P3G65I0.result)
      P3G65I1.result)
      P3G65I2.result)
      P3G65I3.result)
      P3G65I4.result)
      P3G65I5.result)
      P3G65I6.result)
      P3G65I7.result)
      P3G65I8.result)
      P3G65I9.result) (by decide +kernel) (by decide +kernel)

theorem sub3G65I20 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 20
    (46774950272578410738428398801) (-13550244096273470524723022385) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G65I10)
      P3G65I10.result)
      P3G65I11.result)
      P3G65I12.result)
      P3G65I13.result)
      P3G65I14.result)
      P3G65I15.result)
      P3G65I16.result)
      P3G65I17.result)
      P3G65I18.result)
      P3G65I19.result) (by decide +kernel) (by decide +kernel)

theorem sub3G65I30 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 30
    (70391394084049293886068429749) (-21104913622855927684409213896) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G65I20)
      P3G65I20.result)
      P3G65I21.result)
      P3G65I22.result)
      P3G65I23.result)
      P3G65I24.result)
      P3G65I25.result)
      P3G65I26.result)
      P3G65I27.result)
      P3G65I28.result)
      P3G65I29.result) (by decide +kernel) (by decide +kernel)

theorem sub3G65I40 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 40
    (94094362355759696574490658166) (-28945965922114424467362148862) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G65I30)
      P3G65I30.result)
      P3G65I31.result)
      P3G65I32.result)
      P3G65I33.result)
      P3G65I34.result)
      P3G65I35.result)
      P3G65I36.result)
      P3G65I37.result)
      P3G65I38.result)
      P3G65I39.result) (by decide +kernel) (by decide +kernel)

theorem sub3G65I50 : Partial (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 50
    (117839667534300127450743435245) (-36925776707037146898159833913) :=
  partial_to (take (take (take (take (take (take (take (take (take (take (sub3G65I40)
      P3G65I40.result)
      P3G65I41.result)
      P3G65I42.result)
      P3G65I43.result)
      P3G65I44.result)
      P3G65I45.result)
      P3G65I46.result)
      P3G65I47.result)
      P3G65I48.result)
      P3G65I49.result) (by decide +kernel) (by decide +kernel)

theorem line3G65 : Interval (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 65 (117839667534300127450743435245) (-36925776707037146898159833913) :=
  sub3G65I50

theorem head3N66 : Head (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) 66 (296813707145124293376679528879) (3400202892883516763057392619699) :=
  sum_to (advance (head3N65) line3G65) (by decide +kernel) (by decide +kernel)

theorem close3N66 : Third := done head3N66

end
end VortexM2.Boxes
