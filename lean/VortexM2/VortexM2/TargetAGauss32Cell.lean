import VortexM2.FastBiasedCheb
import VortexM2.ConcreteTraceGauss

open Set Finset MeasureTheory
namespace VortexM2
namespace BInt

/-- General Gauss-32 quadrature sum evaluator in `BInt` for `realRegTrace`. -/
def evalGauss32Cell (t p mB hB : BInt) (logArgWs logRatioWs : List BInt) : BInt :=
  let twoH := twoB.mul hB
  let term (i : Fin 32) : BInt :=
    let s := mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one))
    let f := evalRegTrace t p s (logArgWs.getD i.val zero) (logRatioWs.getD i.val zero)
    (gauss32WeightB i).mul f
  twoH.mul (sumFin term)

def evalGauss32CellCheck (d t p mB hB : BInt) (logArgWs logRatioWs : List BInt) : Bool :=
  let twoH := twoB.mul hB
  let nodeOk (i : Fin 32) : Bool :=
    let twoX := twoB.mul (gauss32NodeB i)
    let twoXm1 := twoX.sub one
    let hOff := hB.mul twoXm1
    let s := mB.add hOff
    let la := logArgWs.getD i.val zero
    let lr := logRatioWs.getD i.val zero
    let f := evalRegTrace t p s la lr
    mulSafeB twoB (gauss32NodeB i) && subSafeB twoX one &&
    mulSafeB hB twoXm1 && addSafeB mB hOff &&
    evalRegTraceCheck d t p s la lr &&
    mulSafeB (gauss32WeightB i) f
  let term (i : Fin 32) : BInt :=
    let s := mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one))
    let f := evalRegTrace t p s (logArgWs.getD i.val zero) (logRatioWs.getD i.val zero)
    (gauss32WeightB i).mul f
  mulSafeB twoB hB &&
  (List.finRange 32).all nodeOk &&
  sumFinCheck term &&
  mulSafeB twoH (sumFin term)

theorem encloses_evalGauss32Cell {d t p mB hB : BInt} {dv tv pv m h : ℝ}
    {logArgWs logRatioWs : List BInt}
    (hd : d.Encloses dv) (ht : t.Encloses tv) (hp : p.Encloses pv)
    (hm : mB.Encloses m) (hh : hB.Encloses h)
    (hnodes : ∀ i : Fin 32, m + h * (2 * gauss32Node i - 1) ∈ Ioo (0 : ℝ) Real.pi)
    (hchk : evalGauss32CellCheck d t p mB hB logArgWs logRatioWs = true) :
    (evalGauss32Cell t p mB hB logArgWs logRatioWs).Encloses
      ((2 * h) * (∑ i : Fin 32, gauss32Weight i *
        realRegTrace dv tv pv (m + h * (2 * gauss32Node i - 1)))) := by
  unfold evalGauss32CellCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨h2h, hall⟩, hsumChk⟩, hmulFinal⟩ := hchk
  have htwoH : (twoB.mul hB).Encloses (2 * h) := encloses_mul_of_true encloses_twoB hh h2h
  have hterm : ∀ i : Fin 32,
      ((gauss32WeightB i).mul
        (evalRegTrace t p (mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one)))
          (logArgWs.getD i.val zero) (logRatioWs.getD i.val zero))).Encloses
        (gauss32Weight i * realRegTrace dv tv pv (m + h * (2 * gauss32Node i - 1))) := by
    intro i
    have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hi
    have hs : (mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one))).Encloses
        (m + h * (2 * gauss32Node i - 1)) :=
      encloses_add_of_true hm
        (encloses_mul_of_true hh
          (encloses_sub_of_true
            (encloses_mul_of_true encloses_twoB (gauss32NodeB_sound i) h1)
            encloses_one h2) h3) h4
    have hf := encloses_evalRegTrace hd ht hp hs (hnodes i) h5
    exact encloses_mul_of_true (gauss32WeightB_sound i) hf h6
  have hsum := encloses_sumFin hterm hsumChk
  exact encloses_mul_of_true htwoH hsum hmulFinal

/-! ### Target A: Complete 32-node Gauss-32 Cell at `L = 11/10`, `s ∈ [3/2 - 1/32768, 3/2 + 1/32768]` -/

def targetA_negTenth : BInt := ⟨1329227995784794980321845597362873958, 1329227995784794980321845597362873959⟩
def targetA_mB : BInt := ⟨1329227995786729261633229004042403840, 1329227995786729261633229004042403840⟩
def targetA_hB : BInt := ⟨1329227995784915909797295207699447808, 1329227995784915909797295207699447808⟩
def targetA_logArgObsW : BInt := ⟨1329227995784904875098810712013060837, 1329227995784904875098810712013064837⟩

def targetA_logArgWs : List BInt := [
  ⟨1329227995784530344182732069302034305, 1329227995784530344182732069302038305⟩,
  ⟨1329227995784530344379459172984728031, 1329227995784530344379459172984732031⟩,
  ⟨1329227995784530344731457822310922093, 1329227995784530344731457822310926093⟩,
  ⟨1329227995784530345235520233844332459, 1329227995784530345235520233844336459⟩,
  ⟨1329227995784530345886949400978442718, 1329227995784530345886949400978446718⟩,
  ⟨1329227995784530346679664898556031053, 1329227995784530346679664898556035053⟩,
  ⟨1329227995784530347606265510640373782, 1329227995784530347606265510640377782⟩,
  ⟨1329227995784530348658099447980533629, 1329227995784530348658099447980537629⟩,
  ⟨1329227995784530349825345444167501032, 1329227995784530349825345444167505032⟩,
  ⟨1329227995784530351097104578510213163, 1329227995784530351097104578510217163⟩,
  ⟨1329227995784530352461502101883118877, 1329227995784530352461502101883122877⟩,
  ⟨1329227995784530353905798351696696760, 1329227995784530353905798351696700760⟩,
  ⟨1329227995784530355416507732040516755, 1329227995784530355416507732040520755⟩,
  ⟨1329227995784530356979524651958197069, 1329227995784530356979524651958201069⟩,
  ⟨1329227995784530358580255247163865565, 1329227995784530358580255247163869565⟩,
  ⟨1329227995784530360203753655549027753, 1329227995784530360203753655549031753⟩,
  ⟨1329227995784530361834861574003793515, 1329227995784530361834861574003797515⟩,
  ⟨1329227995784530363458349793410110219, 1329227995784530363458349793410114219⟩,
  ⟨1329227995784530365059060390296713738, 1329227995784530365059060390296717738⟩,
  ⟨1329227995784530366622048247687100828, 1329227995784530366622048247687104828⟩,
  ⟨1329227995784530368132720584157277390, 1329227995784530368132720584157281390⟩,
  ⟨1329227995784530369576973188995376182, 1329227995784530369576973188995380182⟩,
  ⟨1329227995784530370941322092490394657, 1329227995784530370941322092490398657⟩,
  ⟨1329227995784530372213029443615076556, 1329227995784530372213029443615080556⟩,
  ⟨1329227995784530373380222422670054687, 1329227995784530373380222422670058687⟩,
  ⟨1329227995784530374432004084363273528, 1329227995784530374432004084363277528⟩,
  ⟨1329227995784530375358555110052073234, 1329227995784530375358555110052077234⟩,
  ⟨1329227995784530376151225558039325621, 1329227995784530376151225558039329621⟩,
  ⟨1329227995784530376802615890870650864, 1329227995784530376802615890870654864⟩,
  ⟨1329227995784530377306647130187371270, 1329227995784530377306647130187375270⟩,
  ⟨1329227995784530377658623430205785492, 1329227995784530377658623430205789492⟩,
  ⟨1329227995784530377855337835031858405, 1329227995784530377855337835031862405⟩
]

def targetA_logRatioWs : List BInt := [
  ⟨1329227995786735900243024926048517982, 1329227995786735900243024926049517982⟩,
  ⟨1329227995786735901404397208915344208, 1329227995786735901404397208916344208⟩,
  ⟨1329227995786735903482411190726092355, 1329227995786735903482411190727092355⟩,
  ⟨1329227995786735906458131492011967621, 1329227995786735906458131492012967621⟩,
  ⟨1329227995786735910303831789100763940, 1329227995786735910303831789101763940⟩,
  ⟨1329227995786735914983619319470745018, 1329227995786735914983619319471745018⟩,
  ⟨1329227995786735920453804467638238525, 1329227995786735920453804467639238525⟩,
  ⟨1329227995786735926663315135498346488, 1329227995786735926663315135499346488⟩,
  ⟨1329227995786735933554175319758718513, 1329227995786735933554175319759718513⟩,
  ⟨1329227995786735941062047006079248350, 1329227995786735941062047006080248350⟩,
  ⟨1329227995786735949116831114418225686, 1329227995786735949116831114419225686⟩,
  ⟨1329227995786735957643322107921594866, 1329227995786735957643322107922594866⟩,
  ⟨1329227995786735966561910227522908195, 1329227995786735966561910227523908195⟩,
  ⟨1329227995786735975789324823447637122, 1329227995786735975789324823448637122⟩,
  ⟨1329227995786735985239411854743749338, 1329227995786735985239411854744749338⟩,
  ⟨1329227995786735994823938302573617026, 1329227995786735994823938302574617026⟩,
  ⟨1329227995786736004453415989068449281, 1329227995786736004453415989069449281⟩,
  ⟨1329227995786736014037937111242115933, 1329227995786736014037937111243115933⟩,
  ⟨1329227995786736023488013689658351533, 1329227995786736023488013689659351533⟩,
  ⟨1329227995786736032715413094951022178, 1329227995786736032715413094952022178⟩,
  ⟨1329227995786736041633981852166922962, 1329227995786736041633981852167922962⟩,
  ⟨1329227995786736050160450032968665673, 1329227995786736050160450032969665673⟩,
  ⟨1329227995786736058215208728284605756, 1329227995786736058215208728285605756⟩,
  ⟨1329227995786736065723053348142407376, 1329227995786736065723053348143407376⟩,
  ⟨1329227995786736072613885820988126904, 1329227995786736072613885820989126904⟩,
  ⟨1329227995786736078823369164998864184, 1329227995786736078823369164999864184⟩,
  ⟨1329227995786736084293528394956218293, 1329227995786736084293528394957218293⟩,
  ⟨1329227995786736088973292378449355747, 1329227995786736088973292378450355747⟩,
  ⟨1329227995786736092818972377317055429, 1329227995786736092818972377318055429⟩,
  ⟨1329227995786736095794676385261707917, 1329227995786736095794676385262707917⟩,
  ⟨1329227995786736097872678685359173920, 1329227995786736097872678685360173920⟩,
  ⟨1329227995786736099034044330686998296, 1329227995786736099034044330687998296⟩
]

def targetA_dB : BInt := piB.mul (expB targetA_negTenth)
def targetA_tpB : BInt × BInt := evalProfileAndSlope targetA_dB targetA_logArgObsW
def targetA_cellB : BInt :=
  evalGauss32Cell targetA_tpB.1 targetA_tpB.2 targetA_mB targetA_hB targetA_logArgWs targetA_logRatioWs

/-- Single-shot pure-kernel certificate check for all 32 Gauss-32 nodes + error margin `1/10^17`. -/
def targetA_fullCheck : Bool :=
  enclosesRatCheck targetA_negTenth (-1 / 10) &&
  enclosesRatCheck targetA_mB (3 / 2) &&
  enclosesRatCheck targetA_hB (1 / 32768) &&
  expBCheck targetA_negTenth &&
  mulSafeB piB (expB targetA_negTenth) &&
  evalProfileAndSlopeCheck targetA_dB targetA_logArgObsW &&
  evalGauss32CellCheck targetA_dB targetA_tpB.1 targetA_tpB.2 targetA_mB targetA_hB
    targetA_logArgWs targetA_logRatioWs &&
  decide (
    let c := targetA_cellB
    let E : ℤ := 100000000000000000
    (2215012352029 : ℤ) * (BScale : ℤ) ≤ ((c.lo : ℤ) - (BBias : ℤ)) * E - (BScale : ℤ) ∧
    ((c.hi : ℤ) - (BBias : ℤ)) * E + (BScale : ℤ) ≤ (2215012352032 : ℤ) * (BScale : ℤ))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem targetA_fullCheck_ok : targetA_fullCheck = true := by decide +kernel

/-- **TARGET A**: Complete pure-kernel, pure-3-axiom continuous integral certification
for the full 32-node Gauss-32 cell `s ∈ [3/2 - 1/32768, 3/2 + 1/32768]` at `L = 11/10`. -/
theorem targetA_firstRegularCell_integral_enclosure :
    let d := Real.pi * Real.exp (1 - (11 / 10 : ℝ))
    let t := initialNewtonProfile d
    let p := deriv initialNewtonProfile d
    (2215012352029 / 100000000000000000 : ℝ) ≤
      (∫ s in ((3 : ℝ) / 2 - 1 / 32768)..((3 : ℝ) / 2 + 1 / 32768), realRegTrace d t p s) ∧
    (∫ s in ((3 : ℝ) / 2 - 1 / 32768)..((3 : ℝ) / 2 + 1 / 32768), realRegTrace d t p s) ≤
      (2215012352032 / 100000000000000000 : ℝ) := by
  intro d t p
  have hchk := targetA_fullCheck_ok
  unfold targetA_fullCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hnt, hmR⟩, hhR⟩, hexp⟩, hdMul⟩, hprof⟩, hcellChk⟩, ⟨hloBound, hhiBound⟩⟩ := hchk
  have hd_enc : targetA_dB.Encloses d := by
    have h1 : targetA_negTenth.Encloses (1 - (11 / 10 : ℝ)) := by
      have hq := encloses_of_ratCheck hnt
      have heq : ((-1 / 10 : ℚ) : ℝ) = 1 - (11 / 10 : ℝ) := by norm_num
      rwa [heq] at hq
    exact encloses_mul_of_true piB_sound (encloses_expB h1 hexp) hdMul
  have hL : (11 / 10 : ℝ) ∈ Ioc (1 : ℝ) (6 / 5) := by norm_num
  have hd_range : d ∈ Ioo (0 : ℝ) Real.pi := by
    have hr := firstObservation_d_range ⟨hL.1.le, hL.2⟩
    change d ∈ Icc (5 / 2 : ℝ) Real.pi at hr
    refine ⟨by linarith [hr.1], ?_⟩
    have hlt : Real.exp (1 - (11 / 10 : ℝ)) < 1 := by
      calc Real.exp (1 - (11 / 10 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        _ = 1 := Real.exp_zero
    simpa [d] using mul_lt_mul_of_pos_left hlt Real.pi_pos
  have htp_enc := encloses_evalProfileAndSlope hd_enc hd_range hprof
  have hm_enc : targetA_mB.Encloses ((3 : ℝ) / 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using encloses_of_ratCheck hmR
  have hh_enc : targetA_hB.Encloses ((1 : ℝ) / 32768) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using encloses_of_ratCheck hhR
  have hnodes : ∀ i : Fin 32,
      (3 : ℝ) / 2 + (1 / 32768) * (2 * gauss32Node i - 1) ∈ Ioo (0 : ℝ) Real.pi := by
    intro i
    have hi := gauss32Node_interior i
    exact ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2, Real.pi_gt_d2]⟩
  have hquad_enc : targetA_cellB.Encloses
      ((2 * ((1 : ℝ) / 32768)) * (∑ i : Fin 32, gauss32Weight i *
        realRegTrace d t p ((3 : ℝ) / 2 + (1 / 32768) * (2 * gauss32Node i - 1)))) :=
    encloses_evalGauss32Cell hd_enc htp_enc.1 htp_enc.2 hm_enc hh_enc hnodes hcellChk
  have herr : |(∫ s in ((3 : ℝ) / 2 - 1 / 32768)..((3 : ℝ) / 2 + 1 / 32768), realRegTrace d t p s) -
      (2 * ((1 : ℝ) / 32768)) * (∑ i : Fin 32, gauss32Weight i *
        realRegTrace d t p ((3 : ℝ) / 2 + (1 / 32768) * (2 * gauss32Node i - 1)))| ≤ 1 / 10 ^ 17 :=
    firstRegularTrace_gauss_concrete hL
  have habs := abs_le.mp herr
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  have hE : (0 : ℝ) < (100000000000000000 : ℝ) := by norm_num
  have hloR : (2215012352029 / 100000000000000000 : ℝ) ≤ toReal targetA_cellB.lo - 1 / 10 ^ 17 := by
    have htmp : ((2215012352029 : ℤ) * (BScale : ℤ) : ℝ) ≤
        ((((targetA_cellB.lo : ℤ) - (BBias : ℤ)) * 100000000000000000 - (BScale : ℤ)) : ℝ) := by
      exact_mod_cast hloBound
    push_cast at htmp
    unfold toReal
    have hdiv := div_le_div_of_nonneg_right htmp (mul_pos hS hE).le
    have h1 : (2215012352029 : ℝ) * (BScale : ℝ) / ((BScale : ℝ) * 100000000000000000) =
        2215012352029 / 100000000000000000 := by field_simp [hS.ne', hE.ne']; ring
    have h2 : (((targetA_cellB.lo : ℝ) - (BBias : ℝ)) * 100000000000000000 - (BScale : ℝ)) /
        ((BScale : ℝ) * 100000000000000000) =
        ((targetA_cellB.lo : ℝ) - (BBias : ℝ)) / (BScale : ℝ) - 1 / 10 ^ 17 := by
      field_simp [hS.ne', hE.ne']
      norm_num
    linarith
  have hhiR : toReal targetA_cellB.hi + 1 / 10 ^ 17 ≤ (2215012352032 / 100000000000000000 : ℝ) := by
    have htmp : ((((targetA_cellB.hi : ℤ) - (BBias : ℤ)) * 100000000000000000 + (BScale : ℤ)) : ℝ) ≤
        ((2215012352032 : ℤ) * (BScale : ℤ) : ℝ) := by
      exact_mod_cast hhiBound
    push_cast at htmp
    unfold toReal
    have hdiv := div_le_div_of_nonneg_right htmp (mul_pos hS hE).le
    have h1 : (2215012352032 : ℝ) * (BScale : ℝ) / ((BScale : ℝ) * 100000000000000000) =
        2215012352032 / 100000000000000000 := by field_simp [hS.ne', hE.ne']; ring
    have h2 : (((targetA_cellB.hi : ℝ) - (BBias : ℝ)) * 100000000000000000 + (BScale : ℝ)) /
        ((BScale : ℝ) * 100000000000000000) =
        ((targetA_cellB.hi : ℝ) - (BBias : ℝ)) / (BScale : ℝ) + 1 / 10 ^ 17 := by
      field_simp [hS.ne', hE.ne']
      norm_num
    linarith
  exact ⟨by linarith [hloR, hquad_enc.1, habs.1], by linarith [hhiR, hquad_enc.2, habs.2]⟩

#print axioms targetA_fullCheck_ok
#print axioms targetA_firstRegularCell_integral_enclosure

end BInt
end VortexM2
