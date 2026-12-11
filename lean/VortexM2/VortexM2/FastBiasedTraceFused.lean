import VortexM2.FastBiasedCheb
import VortexM2.ArchiveForcingFormula

open Set Finset MeasureTheory
namespace VortexM2

/-- Reflected trace integrand on `(0, π)`: smooth across `s = d`, no diagonal singularity. -/
noncomputable def realReflectedTrace (d t p s : ℝ) : ℝ :=
  Real.exp (-initialNewtonProfile s) * (deriv initialNewtonProfile s + p) *
    (Real.log (kernelDplus d t s (initialNewtonProfile s)) -
     Real.log (kernelN s (initialNewtonProfile s)) - t)

/-- Combined trace integrand `realRegTrace + realReflectedTrace`. -/
noncomputable def realFullTrace (d t p s : ℝ) : ℝ :=
  realRegTrace d t p s + realReflectedTrace d t p s

/-- Exact pointwise algebraic identity connecting `initial_archive_forcing_formula` to
`realRegTrace + realReflectedTrace`. -/
theorem realFullTrace_eq_forcing_integrand {d s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) Real.pi)
    (hN : 0 ≤ kernelN s (initialNewtonProfile s))
    (hDm : 0 ≤ kernelDminus d (initialNewtonProfile d) s (initialNewtonProfile s)) :
    let G := initialNewtonProfile
    let t := G d
    let p := deriv G d
    realFullTrace d t p s =
      ((1 - s / Real.pi) * monoExpr newCoefficients (centerZ s)) *
        (Real.exp (-G s) * (Real.log (kernelDplus d t s (G s)) -
          Real.log (kernelDminus d t s (G s)))) -
      p * (Real.exp (-G s) * kernelW d t s (G s)) := by
  intro G t p
  unfold realFullTrace realReflectedTrace
  rw [realRegTrace_eq_exp_log hs hN hDm]
  rw [initial_profile_deriv_eq_mono hs]
  unfold kernelW
  ring

namespace BInt256
set_option exponentiation.threshold 512

/-- `O(n)` list-tail Chebyshev jet loop (eliminates `List.getD` quadratic traversal). -/
def chebJet256Tail (w2 : I256) : List I256 → List I256 → Jet256 → Bool → Jet256 × Bool
  | [], _, p, ok => (p, ok)
  | _, [], p, ok => (p, ok)
  | c1 :: cs1, c2 :: cs2, p, ok =>
    chebJet256Tail w2 cs1 cs2 (jetStep w2 c1 c2 p) (ok && jetStepCheck w2 c1 c2 p)

private theorem chebJet256Tail_eq_drop (w w2 : I256) :
    ∀ k ≤ 96,
      chebJet256Tail w2 (newCoeffs256.drop k) (newCoeffs2_256.drop k)
        (chebJet256Loop w w2 k).1 (chebJet256Loop w w2 k).2 =
      chebJet256Loop w w2 96 := by
  have hlen1 : newCoeffs256.length = 96 := by decide +kernel
  have hlen2 : newCoeffs2_256.length = 96 := by decide +kernel
  intro k hk
  induction hrem : 96 - k generalizing k with
  | zero =>
    have hkeq : k = 96 := by omega
    subst hkeq
    rw [List.drop_eq_nil_of_le (by omega : newCoeffs256.length ≤ 96)]
    rfl
  | succ m ih =>
    have hklt : k < 96 := by omega
    have hdrop1 : newCoeffs256.drop k =
        newCoeffs256.getD k zero :: newCoeffs256.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : k < newCoeffs256.length)]
      congr 1
      rw [List.getD_eq_getElem _ _ (by omega)]
    have hdrop2 : newCoeffs2_256.drop k =
        newCoeffs2_256.getD k zero :: newCoeffs2_256.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : k < newCoeffs2_256.length)]
      congr 1
      rw [List.getD_eq_getElem _ _ (by omega)]
    rw [hdrop1, hdrop2, chebJet256Tail]
    have hstep : (jetStep w2 (newCoeffs256.getD k zero) (newCoeffs2_256.getD k zero)
        (chebJet256Loop w w2 k).1,
        (chebJet256Loop w w2 k).2 && jetStepCheck w2 (newCoeffs256.getD k zero)
          (newCoeffs2_256.getD k zero) (chebJet256Loop w w2 k).1) =
        chebJet256Loop w w2 (k + 1) := rfl
    have h1 := ih (k + 1) (by omega) (by omega)
    simpa only [← hstep] using h1

theorem chebJet256Tail_full_eq (w : I256) :
    let w2 := mul two w
    chebJet256Tail w2 newCoeffs256 newCoeffs2_256 ⟨one, w, zero, zero, one, zero⟩ (mulSafe two w) =
      chebJet256Loop w w2 96 := by
  exact chebJet256Tail_eq_drop w (mul two w) 0 (by omega)

/-- Single-pass `O(96)` midpoint Chebyshev evaluator returning `((p, pd), ok)`. -/
def evalChebMidpointRun (z : BInt) : (BInt × BInt) × Bool :=
  let zMid := (z.lo + z.hi) / 2
  let rad := (z.hi - z.lo + 1) / 2 + 1
  let zMid256 := liftPos80 zMid
  let twoZ := mul two zMid256
  let wMid := sub twoZ one
  let w2 := mul two wMid
  let (jet, jetOk) :=
    chebJet256Tail w2 newCoeffs256 newCoeffs2_256 ⟨one, wMid, zero, zero, one, zero⟩ (mulSafe two wMid)
  let p0 := proj80 jet.s
  let pd0 := proj80 jet.ds
  let ok :=
    decide (BBias < z.lo) && decide (z.lo ≤ z.hi) && decide (z.hi < BBias + BScale) &&
    mulSafe two zMid256 && subSafe twoZ one &&
    jetOk &&
    proj80Safe jet.s && proj80Safe jet.ds &&
    decide (21 * rad ≤ p0.lo) && decide (900 * rad ≤ pd0.lo)
  ((p0.widen (21 * rad), pd0.widen (900 * rad)), ok)

theorem evalChebMidpointRun_eq (z : BInt) :
    (evalChebMidpointRun z).1 = evalChebMidpoint z ∧
    (evalChebMidpointRun z).2 = evalChebMidpointCheck z := by
  unfold evalChebMidpointRun evalChebMidpoint evalChebMidpointCheck chebJet256
  simp only [chebJet256Tail_full_eq, and_self]

theorem encloses_evalChebMidpointRun {z : BInt} {x : ℝ}
    (hz : z.Encloses x) (hok : (evalChebMidpointRun z).2 = true) :
    (evalChebMidpointRun z).1.1.Encloses (centerPolynomial newCoefficients x) ∧
    (evalChebMidpointRun z).1.2.Encloses (deriv (centerPolynomial newCoefficients) x) := by
  rw [(evalChebMidpointRun_eq z).1]
  rw [(evalChebMidpointRun_eq z).2] at hok
  exact encloses_evalChebMidpoint hz hok

end BInt256

namespace BInt

/-- Single-pass profile + slope evaluator returning `((G s, G' s), ok)`. -/
def evalProfileAndSlopeRun (s logArgW : BInt) : (BInt × BInt) × Bool :=
  let sOver2Pi := divPos s twoPiB
  let oneMinusS2Pi := one.sub sOver2Pi
  let a := s.mul oneMinusS2Pi
  let twoA := twoB.mul a
  let arg := divPos twoA piB
  let zDen := one.sub logArgW
  let z := zDen.invPos
  let ((p, pd), chebOk) := BInt256.evalChebMidpointRun z
  let zp := z.mul p
  let oneMinusZP := one.sub zp
  let prof := a.mul oneMinusZP
  let z2 := z.mul z
  let zpd := z.mul pd
  let pPlusZpd := p.add zpd
  let term := z2.mul pPlusZpd
  let sOverPi := divPos s piB
  let v := one.sub sOverPi
  let bracket := oneMinusZP.sub term
  let slope := v.mul bracket
  let ok :=
    divPosSafeB s twoPiB && subSafeB one sOver2Pi && mulSafeB s oneMinusS2Pi &&
    mulSafeB twoB a && divPosSafeB twoA piB && logWitnessCheck arg logArgW &&
    subSafeB one logArgW && invPosSafeB zDen &&
    chebOk &&
    mulSafeB z p && subSafeB one zp && mulSafeB a oneMinusZP &&
    mulSafeB z z && mulSafeB z pd && addSafeB p zpd && mulSafeB z2 pPlusZpd &&
    divPosSafeB s piB && subSafeB one sOverPi && subSafeB oneMinusZP term &&
    mulSafeB v bracket
  ((prof, slope), ok)

theorem encloses_evalProfileAndSlopeRun {s logArgW : BInt} {x : ℝ}
    (hs : s.Encloses x) (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalProfileAndSlopeRun s logArgW).2 = true) :
    (evalProfileAndSlopeRun s logArgW).1.1.Encloses (initialNewtonProfile x) ∧
    (evalProfileAndSlopeRun s logArgW).1.2.Encloses (deriv initialNewtonProfile x) := by
  have heq : (evalProfileAndSlopeRun s logArgW).1 = evalProfileAndSlope s logArgW ∧
      (evalProfileAndSlopeRun s logArgW).2 = evalProfileAndSlopeCheck s logArgW := by
    unfold evalProfileAndSlopeRun evalProfileAndSlope evalProfileAndSlopeCheck
    simp only [BInt256.evalChebMidpointRun_eq, and_self]
  rw [heq.1]
  rw [heq.2] at hok
  exact encloses_evalProfileAndSlope hs hx hok

/-- Single-pass `realRegTrace` evaluator returning `(val, ok)`. -/
def evalRegTraceRun (d t p s logArgW logRatioW : BInt) : BInt × Bool :=
  let ((gs, gps), profOk) := evalProfileAndSlopeRun s logArgW
  let eNeg := expB gs.neg
  let cG := coshB gs
  let cs := cosB s
  let N := cG.sub cs
  let td := t.sub gs
  let sd := s.sub d
  let cTD := coshB td
  let cSD := cosB sd
  let D := cTD.sub cSD
  let ratio := divPos N D
  let gpsSubP := gps.sub p
  let fac1 := eNeg.mul gpsSubP
  let fac2 := t.add logRatioW
  let val := fac1.mul fac2
  let ok :=
    profOk &&
    negSafeB gs && expBCheck gs.neg &&
    coshBCheck gs && cosBCheck s && subSafeB cG cs && invPosSafeB N &&
    subSafeB t gs && coshBCheck td &&
    subSafeB s d && cosBCheck sd && subSafeB cTD cSD && invPosSafeB D &&
    divPosSafeB N D && logWitnessCheck ratio logRatioW &&
    subSafeB gps p && mulSafeB eNeg gpsSubP &&
    addSafeB t logRatioW && mulSafeB fac1 fac2
  (val, ok)

theorem encloses_evalRegTraceRun {d t p s logArgW logRatioW : BInt} {dv tv pv sv : ℝ}
    (hd : d.Encloses dv) (ht : t.Encloses tv) (hp : p.Encloses pv) (hs : s.Encloses sv)
    (hsv : sv ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalRegTraceRun d t p s logArgW logRatioW).2 = true) :
    (evalRegTraceRun d t p s logArgW logRatioW).1.Encloses (realRegTrace dv tv pv sv) := by
  have heq : (evalRegTraceRun d t p s logArgW logRatioW).1 = evalRegTrace t p s logArgW logRatioW ∧
      (evalRegTraceRun d t p s logArgW logRatioW).2 = evalRegTraceCheck d t p s logArgW logRatioW := by
    unfold evalRegTraceRun evalRegTrace evalRegTraceCheck
    have hps : (evalProfileAndSlopeRun s logArgW).1 = evalProfileAndSlope s logArgW ∧
        (evalProfileAndSlopeRun s logArgW).2 = evalProfileAndSlopeCheck s logArgW := by
      unfold evalProfileAndSlopeRun evalProfileAndSlope evalProfileAndSlopeCheck
      simp only [BInt256.evalChebMidpointRun_eq, and_self]
    simp only [hps.1, hps.2, and_self]
  rw [heq.1]
  rw [heq.2] at hok
  exact encloses_evalRegTrace hd ht hp hs hsv hok

/-- Single-pass `realReflectedTrace` evaluator returning `(val, ok)`. -/
def evalReflectedTraceRun (d t p s logArgW logRefRatioW : BInt) : BInt × Bool :=
  let ((gs, gps), profOk) := evalProfileAndSlopeRun s logArgW
  let eNeg := expB gs.neg
  let cG := coshB gs
  let cs := cosB s
  let N := cG.sub cs
  let td := t.sub gs
  let sdPlus := s.add d
  let cTD := coshB td
  let cSDp := cosB sdPlus
  let Dp := cTD.sub cSDp
  let ratio := divPos Dp N
  let gpsAddP := gps.add p
  let fac1 := eNeg.mul gpsAddP
  let fac2 := logRefRatioW.sub t
  let val := fac1.mul fac2
  let ok :=
    profOk &&
    negSafeB gs && expBCheck gs.neg &&
    coshBCheck gs && cosBCheck s && subSafeB cG cs && invPosSafeB N &&
    subSafeB t gs && coshBCheck td &&
    addSafeB s d && cosBCheck sdPlus && subSafeB cTD cSDp && invPosSafeB Dp &&
    divPosSafeB Dp N && logWitnessCheck ratio logRefRatioW &&
    addSafeB gps p && mulSafeB eNeg gpsAddP &&
    subSafeB logRefRatioW t && mulSafeB fac1 fac2
  (val, ok)

theorem encloses_evalReflectedTraceRun {d t p s logArgW logRefRatioW : BInt} {dv tv pv sv : ℝ}
    (hd : d.Encloses dv) (ht : t.Encloses tv) (hp : p.Encloses pv) (hs : s.Encloses sv)
    (hsv : sv ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalReflectedTraceRun d t p s logArgW logRefRatioW).2 = true) :
    (evalReflectedTraceRun d t p s logArgW logRefRatioW).1.Encloses (realReflectedTrace dv tv pv sv) := by
  unfold evalReflectedTraceRun at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprof, hneg⟩, hexp⟩, hcg⟩, hcs⟩, hsubN⟩, hNpos⟩,
    htd⟩, hctd⟩, hsdp⟩, hcsdp⟩, hsubDp⟩, hDpPos⟩, hdivDpN⟩, hlogR⟩, hgpsp⟩, hfac1⟩, hfac2⟩, hmul⟩ := hok
  obtain ⟨hgs, hgps⟩ := encloses_evalProfileAndSlopeRun hs hsv hprof
  have heNeg := encloses_expB (encloses_neg_of_true hgs hneg) hexp
  have hN : ((coshB (evalProfileAndSlopeRun s logArgW).1.1).sub (cosB s)).Encloses
      (kernelN sv (initialNewtonProfile sv)) :=
    encloses_sub_of_true (encloses_coshB hgs hcg) (encloses_cosB hs hcs) hsubN
  have hDp : ((coshB (t.sub (evalProfileAndSlopeRun s logArgW).1.1)).sub (cosB (s.add d))).Encloses
      (kernelDplus dv tv sv (initialNewtonProfile sv)) := by
    unfold kernelDplus
    exact encloses_sub_of_true
      (encloses_coshB (encloses_sub_of_true ht hgs htd) hctd)
      (encloses_cosB (encloses_add_of_true hs hd hsdp) hcsdp) hsubDp
  have hN_pos := pos_of_invPosSafeB hN hNpos
  have hDp_pos := pos_of_invPosSafeB hDp hDpPos
  have hlog : logRefRatioW.Encloses
      (Real.log (kernelDplus dv tv sv (initialNewtonProfile sv)) -
       Real.log (kernelN sv (initialNewtonProfile sv))) := by
    rw [← Real.log_div hDp_pos.ne' hN_pos.ne']
    exact encloses_logWitness (encloses_divPos_of_true hDp hN hdivDpN) hlogR
  unfold realReflectedTrace
  exact encloses_mul_of_true
    (encloses_mul_of_true heNeg (encloses_add_of_true hgps hp hgpsp) hfac1)
    (encloses_sub_of_true hlog ht hfac2) hmul

/-- Generic single-pass Gauss-32 cell evaluator over ANY `(BInt × Bool)` node evaluator.
Each of the 32 nodes is evaluated EXACTLY ONCE (4× faster than separate value + check!). -/
def evalGauss32Run (mB hB : BInt) (evalNode : Fin 32 → BInt → BInt × Bool) : BInt × Bool :=
  let twoH := twoB.mul hB
  let step (st : BInt × Bool) (i : Fin 32) : BInt × Bool :=
    let twoX := twoB.mul (gauss32NodeB i)
    let twoXm1 := twoX.sub one
    let hOff := hB.mul twoXm1
    let s := mB.add hOff
    let (f, fOk) := evalNode i s
    let term := (gauss32WeightB i).mul f
    let acc' := st.1.add term
    let ok' := st.2 &&
      mulSafeB twoB (gauss32NodeB i) && subSafeB twoX one &&
      mulSafeB hB twoXm1 && addSafeB mB hOff &&
      fOk && mulSafeB (gauss32WeightB i) f && addSafeB st.1 term
    (acc', ok')
  let (sumB, sumOk) := (List.finRange 32).foldl step (zero, true)
  (twoH.mul sumB, mulSafeB twoB hB && sumOk && mulSafeB twoH sumB)

private theorem foldl_gauss32Run_sound
    {mB hB : BInt} {m h : ℝ} (hm : mB.Encloses m) (hh : hB.Encloses h)
    (evalNode : Fin 32 → BInt → BInt × Bool) (fReal : ℝ → ℝ)
    (hEval : ∀ (i : Fin 32) (sB : BInt),
      sB.Encloses (m + h * (2 * gauss32Node i - 1)) →
      (evalNode i sB).2 = true →
      (evalNode i sB).1.Encloses (fReal (m + h * (2 * gauss32Node i - 1)))) :
    ∀ (l : List (Fin 32)) (acc : BInt) (v : ℝ),
      acc.Encloses v →
      (l.foldl (fun (st : BInt × Bool) (i : Fin 32) =>
        let twoX := twoB.mul (gauss32NodeB i)
        let twoXm1 := twoX.sub one
        let hOff := hB.mul twoXm1
        let s := mB.add hOff
        let (f, fOk) := evalNode i s
        let term := (gauss32WeightB i).mul f
        (st.1.add term, st.2 &&
          mulSafeB twoB (gauss32NodeB i) && subSafeB twoX one &&
          mulSafeB hB twoXm1 && addSafeB mB hOff &&
          fOk && mulSafeB (gauss32WeightB i) f && addSafeB st.1 term)) (acc, true)).2 = true →
      (l.foldl (fun (st : BInt × Bool) (i : Fin 32) =>
        let twoX := twoB.mul (gauss32NodeB i)
        let twoXm1 := twoX.sub one
        let hOff := hB.mul twoXm1
        let s := mB.add hOff
        let (f, fOk) := evalNode i s
        let term := (gauss32WeightB i).mul f
        (st.1.add term, st.2 &&
          mulSafeB twoB (gauss32NodeB i) && subSafeB twoX one &&
          mulSafeB hB twoXm1 && addSafeB mB hOff &&
          fOk && mulSafeB (gauss32WeightB i) f && addSafeB st.1 term)) (acc, true)).1.Encloses
        (v + (l.map fun i => gauss32Weight i * fReal (m + h * (2 * gauss32Node i - 1))).sum) := by
  intro l
  induction l with
  | nil =>
    intro acc v hacc _
    simpa only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero] using hacc
  | cons i t ih =>
    intro acc v hacc hchk
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Bool.true_and] at hchk ⊢
    set bStep : Bool :=
      mulSafeB twoB (gauss32NodeB i) && subSafeB (twoB.mul (gauss32NodeB i)) one &&
      mulSafeB hB ((twoB.mul (gauss32NodeB i)).sub one) &&
      addSafeB mB (hB.mul ((twoB.mul (gauss32NodeB i)).sub one)) &&
      (evalNode i (mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one)))).2 &&
      mulSafeB (gauss32WeightB i) (evalNode i (mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one)))).1 &&
      addSafeB acc ((gauss32WeightB i).mul (evalNode i (mB.add (hB.mul ((twoB.mul (gauss32NodeB i)).sub one)))).1)
    have hbTrue : bStep = true := by
      by_contra hf
      have hbFalse : bStep = false := by cases h0 : bStep <;> simp_all
      rw [hbFalse] at hchk
      have hstay : ∀ (l' : List (Fin 32)) (b : BInt),
          (l'.foldl (fun (st : BInt × Bool) (j : Fin 32) =>
            let twoX := twoB.mul (gauss32NodeB j)
            let twoXm1 := twoX.sub one
            let hOff := hB.mul twoXm1
            let s := mB.add hOff
            let (f, fOk) := evalNode j s
            let term := (gauss32WeightB j).mul f
            (st.1.add term, st.2 &&
              mulSafeB twoB (gauss32NodeB j) && subSafeB twoX one &&
              mulSafeB hB twoXm1 && addSafeB mB hOff &&
              fOk && mulSafeB (gauss32WeightB j) f && addSafeB st.1 term)) (b, false)).2 = false := by
        intro l'
        induction l' with
        | nil => intro b; rfl
        | cons x xs ihx =>
          intro b
          simp only [List.foldl_cons, Bool.false_and]
          exact ihx _
      rw [hstay] at hchk
      exact Bool.false_ne_true hchk
    rw [hbTrue] at hchk ⊢
    have hbSplit := hbTrue
    dsimp only [bStep] at hbSplit
    simp only [Bool.and_eq_true] at hbSplit
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hbSplit
    have hs := encloses_add_of_true hm
      (encloses_mul_of_true hh
        (encloses_sub_of_true
          (encloses_mul_of_true encloses_twoB (gauss32NodeB_sound i) h1)
          encloses_one h2) h3) h4
    have hf := hEval i _ hs h5
    have hterm := encloses_mul_of_true (gauss32WeightB_sound i) hf h6
    have hacc' := encloses_add_of_true hacc hterm h7
    simpa [add_assoc] using ih _ _ hacc' hchk

theorem encloses_evalGauss32Run
    {mB hB : BInt} {m h : ℝ} (hm : mB.Encloses m) (hh : hB.Encloses h)
    (evalNode : Fin 32 → BInt → BInt × Bool) (fReal : ℝ → ℝ)
    (hEval : ∀ (i : Fin 32) (sB : BInt),
      sB.Encloses (m + h * (2 * gauss32Node i - 1)) →
      (evalNode i sB).2 = true →
      (evalNode i sB).1.Encloses (fReal (m + h * (2 * gauss32Node i - 1))))
    (hok : (evalGauss32Run mB hB evalNode).2 = true) :
    (evalGauss32Run mB hB evalNode).1.Encloses
      ((2 * h) * (∑ i : Fin 32, gauss32Weight i * fReal (m + h * (2 * gauss32Node i - 1)))) := by
  unfold evalGauss32Run at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨h2h, hsumOk⟩, hmulF⟩ := hok
  have htwoH := encloses_mul_of_true encloses_twoB hh h2h
  have hfold := foldl_gauss32Run_sound hm hh evalNode fReal hEval (List.finRange 32) zero 0
    encloses_zero hsumOk
  rw [zero_add] at hfold
  have hsumEq : ((List.finRange 32).map fun i =>
      gauss32Weight i * fReal (m + h * (2 * gauss32Node i - 1))).sum =
      ∑ i : Fin 32, gauss32Weight i * fReal (m + h * (2 * gauss32Node i - 1)) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange 32)]
    congr 1
    ext i
    simp
  rw [hsumEq] at hfold
  exact encloses_mul_of_true htwoH hfold hmulF

#print axioms encloses_evalRegTraceRun
#print axioms encloses_evalReflectedTraceRun
#print axioms encloses_evalGauss32Run

end BInt
end VortexM2
