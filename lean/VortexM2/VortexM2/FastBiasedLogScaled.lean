import VortexM2.FastBiasedTraceFused
import VortexM2.FastBiasedSpeedup

open Set Finset
namespace VortexM2
namespace BInt

/-! ### Arbitrary-Range Positive `log` via Exact Power-of-2 Scaling (`mulPow2Pos`)

`expB` requires `|x| ≤ 4`, so `logWitnessCheck x y` only works for `x ∈ [e^(-4), e^4]`.
For any positive `v ≤ e^4` (including `v ≈ 2^(-64)` near `s = 0` or `s = d ± 2^(-31)`),
multiplying `x : BInt` by `2^k` (`k : ℕ`) shifts `v * 2^k` into `[1/2, 2]` with **zero rounding error**,
then `Real.log v = Real.log (v * 2^k) - k * Real.log 2`.
-/

/-- Encloses `Real.log 2 ≈ 0.6931471805599453...`. -/
def ln2B : BInt :=
  ⟨1329227995785753836427179061521663483, 1329227995785753836427179061521665483⟩

theorem encloses_ln2B : ln2B.Encloses (Real.log 2) :=
  encloses_logWitness encloses_twoB (by decide +kernel)

/-- Exact scaling of a positive `BInt` (`BBias < x.lo`) by `2^k`. Zero rounding error! -/
def mulPow2Pos (x : BInt) (k : ℕ) : BInt :=
  ⟨BBias + (x.lo - BBias) * 2 ^ k, BBias + (x.hi - BBias) * 2 ^ k⟩

theorem encloses_mulPow2Pos {x : BInt} {v : ℝ} {k : ℕ}
    (hx : x.Encloses v) (hpos : BBias < x.lo) :
    (mulPow2Pos x k).Encloses (v * (2 : ℝ) ^ k) := by
  have hlo_ge : BBias ≤ x.lo := hpos.le
  have hhi_ge : BBias ≤ x.hi := le_trans hlo_ge (by
    have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
    have h1 : toReal x.lo ≤ toReal x.hi := hx.1.trans hx.2
    unfold toReal at h1
    rw [div_le_div_iff_of_pos_right hS] at h1
    exact_mod_cast (by linarith : (x.lo : ℝ) ≤ (x.hi : ℝ)))
  have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  constructor
  · unfold mulPow2Pos toReal
    dsimp only
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlo_ge, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : toReal x.lo * (2 : ℝ) ^ k ≤ v * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hx.1 h2k_nn
    unfold toReal at h1
    calc ((BBias : ℝ) + ((x.lo : ℝ) - (BBias : ℝ)) * (2 : ℝ) ^ k - (BBias : ℝ)) / (BScale : ℝ)
        = (((x.lo : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) * (2 : ℝ) ^ k := by ring
      _ ≤ v * (2 : ℝ) ^ k := h1
  · unfold mulPow2Pos toReal
    dsimp only
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hhi_ge, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : v * (2 : ℝ) ^ k ≤ toReal x.hi * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hx.2 h2k_nn
    unfold toReal at h2
    calc v * (2 : ℝ) ^ k
        ≤ (((x.hi : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) * (2 : ℝ) ^ k := h2
      _ = ((BBias : ℝ) + ((x.hi : ℝ) - (BBias : ℝ)) * (2 : ℝ) ^ k - (BBias : ℝ)) / (BScale : ℝ) := by ring

/-- Exact scaling of a nonnegative `BInt` (`BBias ≤ x.lo`) by `k : ℕ`. -/
def scaleNatPos (k : ℕ) (x : BInt) : BInt :=
  ⟨BBias + k * (x.lo - BBias), BBias + k * (x.hi - BBias)⟩

theorem encloses_scaleNatPos {x : BInt} {v : ℝ} {k : ℕ}
    (hx : x.Encloses v) (hnn : BBias ≤ x.lo) :
    (scaleNatPos k x).Encloses ((k : ℝ) * v) := by
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  have hhi_ge : BBias ≤ x.hi := le_trans hnn (by
    have h1 : toReal x.lo ≤ toReal x.hi := hx.1.trans hx.2
    unfold toReal at h1
    rw [div_le_div_iff_of_pos_right hS] at h1
    exact_mod_cast (by linarith : (x.lo : ℝ) ≤ (x.hi : ℝ)))
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor
  · unfold scaleNatPos toReal
    dsimp only
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hnn]
    have h1 : (k : ℝ) * toReal x.lo ≤ (k : ℝ) * v := mul_le_mul_of_nonneg_left hx.1 hk_nn
    unfold toReal at h1
    calc ((BBias : ℝ) + (k : ℝ) * ((x.lo : ℝ) - (BBias : ℝ)) - (BBias : ℝ)) / (BScale : ℝ)
        = (k : ℝ) * (((x.lo : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) := by ring
      _ ≤ (k : ℝ) * v := h1
  · unfold scaleNatPos toReal
    dsimp only
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hhi_ge]
    have h2 : (k : ℝ) * v ≤ (k : ℝ) * toReal x.hi := mul_le_mul_of_nonneg_left hx.2 hk_nn
    unfold toReal at h2
    calc (k : ℝ) * v
        ≤ (k : ℝ) * (((x.hi : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) := h2
      _ = ((BBias : ℝ) + (k : ℝ) * ((x.hi : ℝ) - (BBias : ℝ)) - (BBias : ℝ)) / (BScale : ℝ) := by ring

/-- Fast range-only witness-checked logarithm on `|y| ≤ 4` (uses 4-squaring `expB4` on `|y| ≤ 1`). -/
def logWitnessCheckRange (x y : BInt) : Bool :=
  if expSmallRangeOk (mkPoint y.lo) && expSmallRangeOk (mkPoint y.hi) then
    logWitnessCheckFast x y
  else
    let elo := expB (mkPoint y.lo)
    let ehi := expB (mkPoint y.hi)
    decide (BBias < x.lo) &&
    expRangeOk (mkPoint y.lo) && expRangeOk (mkPoint y.hi) &&
    decide (elo.hi ≤ x.lo) && decide (x.hi ≤ ehi.lo)

theorem encloses_logWitnessRange {x y : BInt} {v : ℝ}
    (hx : x.Encloses v) (hc : logWitnessCheckRange x y = true) :
    y.Encloses (Real.log v) := by
  unfold logWitnessCheckRange at hc
  split_ifs at hc with hsmall
  · exact encloses_logWitnessFast hx hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hpos, helo⟩, hehi⟩, hle1⟩, hle2⟩ := hc
    have h1 := (encloses_expB_of_range (x := mkPoint y.lo) (v := toReal y.lo) ⟨le_rfl, le_rfl⟩ helo).1
    have h2 := (encloses_expB_of_range (x := mkPoint y.hi) (v := toReal y.hi) ⟨le_rfl, le_rfl⟩ hehi).1
    have hlo : Real.exp (toReal y.lo) ≤ toReal x.lo := by
      refine h1.2.trans ?_
      unfold toReal
      apply div_le_div_of_nonneg_right _ BScale_pos.le
      have : ((expB (mkPoint y.lo)).hi : ℝ) ≤ (x.lo : ℝ) := by exact_mod_cast hle1
      linarith
    have hhi : toReal x.hi ≤ Real.exp (toReal y.hi) := by
      refine le_trans ?_ h2.1
      unfold toReal
      apply div_le_div_of_nonneg_right _ BScale_pos.le
      have : (x.hi : ℝ) ≤ ((expB (mkPoint y.hi)).lo : ℝ) := by exact_mod_cast hle2
      linarith
    exact encloses_log_of_exp_check hx hpos hlo hhi

/-- Scaled witness-checked logarithm: given `x` enclosing `v > 0` and `yRed` enclosing `log(v * 2^k)`,
returns `(yRed - k * ln2B, ok)` enclosing `Real.log v`. -/
def evalLogScaled (x yRed : BInt) (k : ℕ) : BInt × Bool :=
  let xScaled := mulPow2Pos x k
  let kLn2 := scaleNatPos k ln2B
  let res := yRed.sub kLn2
  let ok := decide (BBias < x.lo) && logWitnessCheckRange xScaled yRed && subSafeB yRed kLn2
  (res, ok)

theorem encloses_evalLogScaled {x yRed : BInt} {v : ℝ} {k : ℕ}
    (hx : x.Encloses v) (hok : (evalLogScaled x yRed k).2 = true) :
    (evalLogScaled x yRed k).1.Encloses (Real.log v) := by
  unfold evalLogScaled at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hpos, hlog⟩, hsub⟩ := hok
  have hv_pos : 0 < v := by
    have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
    have h1 : (0 : ℝ) < toReal x.lo := by
      unfold toReal
      apply div_pos _ hS
      have : (BBias : ℝ) < (x.lo : ℝ) := by exact_mod_cast hpos
      linarith
    exact lt_of_lt_of_le h1 hx.1
  have hScaled := encloses_mulPow2Pos (k := k) hx hpos
  have hLogScaled := encloses_logWitnessRange hScaled hlog
  have hKLn2 : (scaleNatPos k ln2B).Encloses ((k : ℝ) * Real.log 2) :=
    encloses_scaleNatPos encloses_ln2B (by decide +kernel)
  have hSub := encloses_sub_of_true hLogScaled hKLn2 hsub
  have heq : Real.log (v * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 = Real.log v := by
    rw [Real.log_mul hv_pos.ne' (by positivity), Real.log_pow]; ring
  rwa [heq] at hSub

/-! ### Scaled Profile, Slope, and `q = g / s` Evaluator -/

def evalProfileSlopeQFromCheb (s oneMinus a z p pd : BInt) : (BInt × BInt × BInt) × Bool :=
  let zp := z.mul p
  let oneMinusZP := one.sub zp
  let q := oneMinus.mul oneMinusZP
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
    mulSafeB z p && subSafeB one zp && mulSafeB oneMinus oneMinusZP && mulSafeB a oneMinusZP &&
    mulSafeB z z && mulSafeB z pd && addSafeB p zpd && mulSafeB z2 pPlusZpd &&
    divPosSafeB s piB && subSafeB one sOverPi && subSafeB oneMinusZP term &&
    mulSafeB v bracket
  ((prof, slope, q), ok)

private theorem encloses_evalProfileSlopeQFromCheb
    {s oneMinus a z p pd : BInt} {x : ℝ}
    (hs : s.Encloses x) (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (h1m : oneMinus.Encloses (1 - x / (2 * Real.pi)))
    (ha : a.Encloses (centerA x))
    (hz : z.Encloses (centerZ x))
    (hp : p.Encloses (centerPolynomial newCoefficients (centerZ x)))
    (hpd : pd.Encloses (deriv (centerPolynomial newCoefficients) (centerZ x)))
    (hok : (evalProfileSlopeQFromCheb s oneMinus a z p pd).2 = true) :
    let r := (evalProfileSlopeQFromCheb s oneMinus a z p pd).1
    r.1.Encloses (initialNewtonProfile x) ∧
    r.2.1.Encloses (deriv initialNewtonProfile x) ∧
    r.2.2.Encloses (initialNewtonProfile x / x) := by
  unfold evalProfileSlopeQFromCheb at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, hq⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩ := hok
  have hzp := encloses_mul_of_true hz hp h12
  have h1zp := encloses_sub_of_true encloses_one hzp h13
  have hprofEq : initialNewtonProfile x = newCenter x := by
    change clampedCandidate newCoefficients x + extendedPerturbation
      (weightedBanachEquiv (0 : WeightedBanach)) x = newCenter x
    rw [show clampedCandidate newCoefficients x = newCenter x from
      clampedCandidate_matches newCoefficients (⟨x, ⟨hx.1.le, hx.2.le⟩⟩ : PhaseInterval)]
    simp [extendedPerturbation, weightedBanachEquiv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprofEq]
    exact encloses_mul_of_true ha h1zp h14
  · rw [initial_profile_deriv_eq_mono hx, monoExpr_eq, pow_two]
    have hv := encloses_sub_of_true encloses_one (encloses_divPos_of_true hs piB_sound h19) h20
    have hterm := encloses_mul_of_true (encloses_mul_of_true hz hz h15)
      (encloses_add_of_true hp (encloses_mul_of_true hz hpd h16) h17) h18
    exact encloses_mul_of_true hv (encloses_sub_of_true h1zp hterm h21) h22
  · rw [hprofEq]
    have hdivEq : newCenter x / x = (1 - x / (2 * Real.pi)) * (1 - centerZ x * centerPolynomial newCoefficients (centerZ x)) := by
      have hnc : newCenter x = centerA x * (1 - centerZ x * centerPolynomial newCoefficients (centerZ x)) := rfl
      rw [hnc, show centerA x = x * (1 - x / (2 * Real.pi)) from rfl, mul_assoc,
        mul_div_cancel_left₀ _ hx.1.ne']
    rw [hdivEq]
    exact encloses_mul_of_true h1m h1zp hq

/-- Evaluates `(g(s), g'(s), g(s)/s)` using scaled `log(centerArg s)` so `s` works down to `2^(-50)`. -/
def evalProfileSlopeQScaledRun (s logArgRed : BInt) (kArg : ℕ) : (BInt × BInt × BInt) × Bool :=
  let sOver2Pi := divPos s twoPiB
  let oneMinus := one.sub sOver2Pi
  let a := s.mul oneMinus
  let twoA := twoB.mul a
  let arg := divPos twoA piB
  let logRes := evalLogScaled arg logArgRed kArg
  let oneMinusLog := one.sub logRes.1
  let z := oneMinusLog.invPos
  let cheb := BInt256.evalChebClenshawRun z
  let step := evalProfileSlopeQFromCheb s oneMinus a z cheb.1.1 cheb.1.2
  let ok1 :=
    divPosSafeB s twoPiB && subSafeB one sOver2Pi && mulSafeB s oneMinus &&
    mulSafeB twoB a && divPosSafeB twoA piB && logRes.2 &&
    subSafeB one logRes.1 && invPosSafeB oneMinusLog
  (step.1, ok1 && cheb.2 && step.2)

theorem encloses_evalProfileSlopeQScaledRun {s logArgRed : BInt} {kArg : ℕ} {x : ℝ}
    (hs : s.Encloses x) (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalProfileSlopeQScaledRun s logArgRed kArg).2 = true) :
    let r := (evalProfileSlopeQScaledRun s logArgRed kArg).1
    r.1.Encloses (initialNewtonProfile x) ∧
    r.2.1.Encloses (deriv initialNewtonProfile x) ∧
    r.2.2.Encloses (initialNewtonProfile x / x) := by
  unfold evalProfileSlopeQScaledRun at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hok1, hcheb⟩, hstep⟩ := hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok1
  have h1m := encloses_sub_of_true encloses_one (encloses_divPos_of_true hs twoPiB_sound h1) h2
  have ha := encloses_mul_of_true hs h1m h3
  have harg := encloses_divPos_of_true (encloses_mul_of_true encloses_twoB ha h4) piB_sound h5
  have hlog := encloses_evalLogScaled harg h6
  have hzDen := encloses_sub_of_true encloses_one hlog h7
  have hz : ((one.sub (evalLogScaled (divPos (twoB.mul (s.mul (one.sub (divPos s twoPiB)))) piB)
      logArgRed kArg).1).invPos).Encloses (centerZ x) := by
    unfold centerZ
    rw [if_neg hx.1.ne', ← one_div, one_div]
    exact encloses_invPos_of_true hzDen h8
  obtain ⟨hp, hpd⟩ := BInt256.encloses_evalChebClenshawRun hz hcheb
  exact encloses_evalProfileSlopeQFromCheb hs hx h1m ha hz hp hpd hstep

/-! ### Full Trace Evaluator Using Separate Scaled Logs (`log N`, `log Dm`, `log Dp`) -/

/-- Scaled `realFullTrace` evaluator for standard `s ≥ 2^(-30)` (avoids `N / Dm` overflow!). -/
def evalFullTraceScaledRun (d t p s logArgRed logNRed logDmRed logDpRed : BInt)
    (kArg kN kDm kDp : ℕ) : BInt × Bool :=
  let ((gs, gps, _), profOk) := evalProfileSlopeQScaledRun s logArgRed kArg
  let eNeg := expB gs.neg
  let cG := coshB gs
  let cs := cosB s
  let N := cG.sub cs
  let td := t.sub gs
  let cTD := coshB td
  let sd := s.sub d
  let cSD := cosB sd
  let Dm := cTD.sub cSD
  let sdPlus := s.add d
  let cSDp := cosB sdPlus
  let Dp := cTD.sub cSDp
  let (logN, logNOk) := evalLogScaled N logNRed kN
  let (logDm, logDmOk) := evalLogScaled Dm logDmRed kDm
  let (logDp, logDpOk) := evalLogScaled Dp logDpRed kDp
  -- Reg part: e^(-g) * (g' - p) * (t + (logN - logDm))
  let logReg := logN.sub logDm
  let gpsSubP := gps.sub p
  let fac1Reg := eNeg.mul gpsSubP
  let fac2Reg := t.add logReg
  let valReg := fac1Reg.mul fac2Reg
  -- Ref part: e^(-g) * (g' + p) * ((logDp - logN) - t)
  let logRef := logDp.sub logN
  let gpsAddP := gps.add p
  let fac1Ref := eNeg.mul gpsAddP
  let fac2Ref := logRef.sub t
  let valRef := fac1Ref.mul fac2Ref
  let val := valReg.add valRef
  let ok :=
    profOk &&
    negSafeB gs && expRangeOk gs.neg &&
    expRangeOk gs && cosRangeOk s && subSafeB cG cs && invPosSafeB N &&
    subSafeB t gs && expRangeOk td &&
    subSafeB s d && cosRangeOk sd && subSafeB cTD cSD && invPosSafeB Dm &&
    addSafeB s d && cosRangeOk sdPlus && subSafeB cTD cSDp && invPosSafeB Dp &&
    logNOk && logDmOk && logDpOk &&
    subSafeB logN logDm && subSafeB gps p && mulSafeB eNeg gpsSubP &&
    addSafeB t logReg && mulSafeB fac1Reg fac2Reg &&
    subSafeB logDp logN && addSafeB gps p && mulSafeB eNeg gpsAddP &&
    subSafeB logRef t && mulSafeB fac1Ref fac2Ref &&
    addSafeB valReg valRef
  (val, ok)

theorem encloses_evalFullTraceScaledRun
    {d t p s logArgRed logNRed logDmRed logDpRed : BInt} {kArg kN kDm kDp : ℕ}
    {dv tv pv sv : ℝ}
    (hd : d.Encloses dv) (ht : t.Encloses tv) (hp : p.Encloses pv) (hs : s.Encloses sv)
    (hsv : sv ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalFullTraceScaledRun d t p s logArgRed logNRed logDmRed logDpRed kArg kN kDm kDp).2 = true) :
    (evalFullTraceScaledRun d t p s logArgRed logNRed logDmRed logDpRed kArg kN kDm kDp).1.Encloses
      (realFullTrace dv tv pv sv) := by
  unfold evalFullTraceScaledRun at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprof, hneg⟩, hexp⟩, hcg⟩, hcs⟩, hsubN⟩, hNpos⟩,
    htd⟩, hctd⟩, hsd⟩, hcsd⟩, hsubDm⟩, hDmPos⟩, hsdp⟩, hcsdp⟩, hsubDp⟩, hDpPos⟩,
    hlogNOk⟩, hlogDmOk⟩, hlogDpOk⟩,
    hsubLogReg⟩, hgpsSub⟩, hfac1Reg⟩, hfac2Reg⟩, hmulReg⟩,
    hsubLogRef⟩, hgpsAdd⟩, hfac1Ref⟩, hfac2Ref⟩, hmulRef⟩, haddTot⟩ := hok
  obtain ⟨hgs, hgps, _⟩ := encloses_evalProfileSlopeQScaledRun hs hsv hprof
  have heNeg := (encloses_expB_of_range (encloses_neg_of_true hgs hneg) hexp).1
  set gsB := (evalProfileSlopeQScaledRun s logArgRed kArg).1.1
  set gpsB := (evalProfileSlopeQScaledRun s logArgRed kArg).1.2.1
  set NB := (coshB gsB).sub (cosB s)
  set DmB := (coshB (t.sub gsB)).sub (cosB (s.sub d))
  set DpB := (coshB (t.sub gsB)).sub (cosB (s.add d))
  have hN : NB.Encloses (kernelN sv (initialNewtonProfile sv)) :=
    encloses_sub_of_true (encloses_coshB_of_range hgs hcg) (encloses_cosB_of_range hs hcs) hsubN
  have hcTD : (coshB (t.sub gsB)).Encloses (Real.cosh (tv - initialNewtonProfile sv)) :=
    encloses_coshB_of_range (encloses_sub_of_true ht hgs htd) hctd
  have hDm : DmB.Encloses (kernelDminus dv tv sv (initialNewtonProfile sv)) := by
    unfold kernelDminus
    exact encloses_sub_of_true hcTD (encloses_cosB_of_range (encloses_sub_of_true hs hd hsd) hcsd) hsubDm
  have hDp : DpB.Encloses (kernelDplus dv tv sv (initialNewtonProfile sv)) := by
    unfold kernelDplus
    exact encloses_sub_of_true hcTD (encloses_cosB_of_range (encloses_add_of_true hs hd hsdp) hcsdp) hsubDp
  have hN_pos := pos_of_invPosSafeB hN hNpos
  have hDm_pos := pos_of_invPosSafeB hDm hDmPos
  have hDp_pos := pos_of_invPosSafeB hDp hDpPos
  have hlogN := encloses_evalLogScaled hN hlogNOk
  have hlogDm := encloses_evalLogScaled hDm hlogDmOk
  have hlogDp := encloses_evalLogScaled hDp hlogDpOk
  have hlogReg := encloses_sub_of_true hlogN hlogDm hsubLogReg
  have hlogRef := encloses_sub_of_true hlogDp hlogN hsubLogRef
  have hReg : ((expB gsB.neg).mul (gpsB.sub p)).mul
        (t.add ((evalLogScaled NB logNRed kN).1.sub (evalLogScaled DmB logDmRed kDm).1)) |>.Encloses
      (realRegTrace dv tv pv sv) := by
    rw [realRegTrace_eq_exp_log hsv hN_pos.le hDm_pos.le]
    exact encloses_mul_of_true
      (encloses_mul_of_true heNeg (encloses_sub_of_true hgps hp hgpsSub) hfac1Reg)
      (encloses_add_of_true ht hlogReg hfac2Reg) hmulReg
  have hRef : ((expB gsB.neg).mul (gpsB.add p)).mul
        (((evalLogScaled DpB logDpRed kDp).1.sub (evalLogScaled NB logNRed kN).1).sub t) |>.Encloses
      (realReflectedTrace dv tv pv sv) := by
    unfold realReflectedTrace
    exact encloses_mul_of_true
      (encloses_mul_of_true heNeg (encloses_add_of_true hgps hp hgpsAdd) hfac1Ref)
      (encloses_sub_of_true hlogRef ht hfac2Ref) hmulRef
  unfold realFullTrace
  exact encloses_add_of_true hReg hRef haddTot

/-! ### Small-`s` Full Trace Evaluator (`0 < s ≤ 2^(-28)`): Avoids `N = cosh(g) - cos(s)` Cancellation! -/

private theorem one_sub_cos_div_sq_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2 ^ (-23 : ℤ)) :
    1 / 2 - (2 : ℝ) ^ (-42 : ℤ) ≤ (1 - Real.cos s) / s ^ 2 ∧
    (1 - Real.cos s) / s ^ 2 ≤ 1 / 2 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
  constructor
  · have hcos_ub : Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
      have hu0 : 0 < s / 2 := by positivity
      have hu1 : s / 2 ≤ 1 := by linarith [show (2 : ℝ) ^ (-23 : ℤ) ≤ 1 by norm_num]
      have hsin : s / 2 - (s / 2) ^ 3 / 6 ≤ Real.sin (s / 2) := by
        have hmono : MonotoneOn (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · fun_prop
          · fun_prop
          · intro u _
            have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
                (Real.cos u - (1 - u ^ 2 / 2)) u := by
              have h1 := (Real.hasDerivAt_sin u).sub
                ((hasDerivAt_id u).sub (((hasDerivAt_pow 3 u).div_const 6)))
              convert h1 using 1; ring
            rw [hd.deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
        have h0 := hmono left_mem_Ici hu0.le hu0.le
        simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
        linarith
      have hsin_nn : 0 ≤ s / 2 - (s / 2) ^ 3 / 6 := by nlinarith
      have hsq : (s / 2 - (s / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (s / 2) ^ 2 :=
        pow_le_pow_left₀ hsin_nn hsin 2
      have hcos_eq : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
        have := Real.cos_two_mul' (s / 2)
        have h2 : 2 * (s / 2) = s := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (s / 2)
        linarith
      nlinarith [sq_nonneg ((s / 2) ^ 3)]
    rw [le_div_iff₀ hs2]
    have hs4 : s ^ 4 / 24 ≤ (2 : ℝ) ^ (-42 : ℤ) * s ^ 2 := by
      have h1 : s ^ 2 ≤ ((2 : ℝ) ^ (-23 : ℤ)) ^ 2 := by nlinarith
      have h2 : ((2 : ℝ) ^ (-23 : ℤ)) ^ 2 / 24 ≤ (2 : ℝ) ^ (-42 : ℤ) := by norm_num
      calc s ^ 4 / 24 = (s ^ 2 / 24) * s ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ (-23 : ℤ)) ^ 2 / 24) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hs2.le
        _ ≤ (2 : ℝ) ^ (-42 : ℤ) * s ^ 2 := mul_le_mul_of_nonneg_right h2 hs2.le
    linarith
  · rw [div_le_iff₀ hs2]
    linarith [Real.one_sub_sq_div_two_le_cos (x := s)]

private theorem cosh_sub_one_div_sq_bounds {g : ℝ} (hg : |g| ≤ (2 : ℝ) ^ (-21 : ℤ)) :
    g ^ 2 / 2 ≤ Real.cosh g - 1 ∧
    Real.cosh g - 1 ≤ (1 / 2 + (2 : ℝ) ^ (-42 : ℤ)) * g ^ 2 := by
  have h1 : |g| ≤ 1 := hg.trans (by norm_num)
  have hpos := Real.exp_bound (x := g) h1 (n := 4) (by norm_num)
  have hneg := Real.exp_bound (x := -g) (by rwa [abs_neg]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hpos hneg
  norm_num at hpos hneg
  have hp := abs_le.mp hpos
  have hn := abs_le.mp hneg
  have hcosh : Real.cosh g = (Real.exp g + Real.exp (-g)) / 2 := Real.cosh_eq g
  have hlo_exact : g ^ 2 / 2 ≤ Real.cosh g - 1 := by
    have hsinh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := by
      intro u hu
      have hmono : MonotoneOn (fun t : ℝ => Real.exp t - Real.exp (-t) - 2 * t) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · fun_prop
        · intro t _
          have hd : HasDerivAt (fun x : ℝ => Real.exp x - Real.exp (-x) - 2 * x)
              (Real.exp t + Real.exp (-t) - 2) t := by
            have h1 := (Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
            have h2 := h1.sub ((hasDerivAt_id t).const_mul 2)
            convert h2 using 1; ring
          rw [hd.deriv]
          have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
          have heq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 = Real.exp t + Real.exp (-t) - 2 := by
            rw [sub_sq, pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            have h1 : t / 2 + t / 2 = t := by ring
            have h2 : t / 2 + -(t / 2) = 0 := by ring
            have h3 : -(t / 2) + -(t / 2) = -t := by ring
            rw [h1, h2, h3, Real.exp_zero]; ring
          linarith
      have h0 := hmono (left_mem_Ici) hu hu
      simp only [neg_zero, Real.exp_zero, mul_zero, sub_self] at h0
      rw [Real.sinh_eq]; linarith
    have habs_sinh : |g| / 2 ≤ Real.sinh (|g| / 2) := hsinh (|g| / 2) (by positivity)
    have hsq : (|g| / 2) ^ 2 ≤ Real.sinh (|g| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) habs_sinh 2
    have hcosh_eq : Real.cosh |g| - 1 = 2 * Real.sinh (|g| / 2) ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      rw [div_pow, sub_sq, pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have h1 : |g| / 2 + |g| / 2 = |g| := by ring
      have h2 : |g| / 2 + -(|g| / 2) = 0 := by ring
      have h3 : -(|g| / 2) + -(|g| / 2) = -|g| := by ring
      rw [h1, h2, h3, Real.exp_zero]; ring
    rw [← Real.cosh_abs g, hcosh_eq]
    have hgsq : |g| ^ 2 = g ^ 2 := sq_abs g
    nlinarith
  constructor
  · exact hlo_exact
  · have hsum_hi : Real.cosh g ≤ 1 + g ^ 2 / 2 + |g| ^ 4 * (5 / 96) := by
      rw [hcosh]
      have hneg_sq : (-g) ^ 2 = g ^ 2 := by ring
      have hneg_cu : (-g) ^ 3 = -(g ^ 3) := by ring
      have habs : |-g| = |g| := abs_neg g
      linarith [hp.2, hn.2]
    have hg4 : |g| ^ 4 * (5 / 96) ≤ (2 : ℝ) ^ (-42 : ℤ) * g ^ 2 := by
      have hg2 : g ^ 2 ≤ ((2 : ℝ) ^ (-21 : ℤ)) ^ 2 := by
        have := abs_le.mp hg; nlinarith
      have hnum : ((2 : ℝ) ^ (-21 : ℤ)) ^ 2 * (5 / 96) ≤ (2 : ℝ) ^ (-42 : ℤ) := by norm_num
      have hgsq : |g| ^ 4 = g ^ 2 * g ^ 2 := by
        calc |g| ^ 4 = (|g| ^ 2) ^ 2 := by ring
          _ = (g ^ 2) ^ 2 := by rw [sq_abs]
          _ = g ^ 2 * g ^ 2 := by ring
      rw [hgsq]
      calc g ^ 2 * g ^ 2 * (5 / 96)
          = (g ^ 2 * (5 / 96)) * g ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ (-21 : ℤ)) ^ 2 * (5 / 96)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg2 (by norm_num)) (sq_nonneg g)
        _ ≤ (2 : ℝ) ^ (-42 : ℤ) * g ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg g)
    linarith

/-- Constant `BInt` enclosing `[1/2 - 2^(-42), 1/2]` for `(1 - cos s) / s^2` on `s ∈ (0, 2^(-23)]`. -/
def halfSub2m52B : BInt :=
  ⟨BBias + BScale / 2 - 2 ^ 38, BBias + BScale / 2⟩

/-- Constant `BInt` enclosing `[1/2, 1/2 + 2^(-42)]` for `(cosh g - 1) / g^2` on `|g| ≤ 2^(-21)`. -/
def halfAdd2m52B : BInt :=
  ⟨BBias + BScale / 2, BBias + BScale / 2 + 2 ^ 38⟩

/-- Scaled `realFullTrace` evaluator for small `s ∈ (0, 2^(-28)]`: computes `N / s^2` directly
without `cosh(g) - cos(s)` cancellation, and uses `log N = log(N / s^2) + 2 * log s`. -/
def evalFullTraceSmallSRun (d t p s logArgRed logSRed logN2Red logDmRed logDpRed : BInt)
    (kArg kS kN2 kDm kDp : ℕ) : BInt × Bool :=
  let ((gs, gps, q), profOk) := evalProfileSlopeQScaledRun s logArgRed kArg
  let eNeg := expB gs.neg
  -- `N / s^2 ∈ q^2 * [1/2, 1/2 + 2^(-52)] + [1/2 - 2^(-52), 1/2]`
  let q2 := q.mul q
  let q2Term := q2.mul halfAdd2m52B
  let N2 := q2Term.add halfSub2m52B
  let (logS, logSOk) := evalLogScaled s logSRed kS
  let twoLogS := twoB.mul logS
  let (logN2, logN2Ok) := evalLogScaled N2 logN2Red kN2
  let logN := logN2.add twoLogS
  let td := t.sub gs
  let cTD := coshB td
  let sd := s.sub d
  let cSD := cosB sd
  let Dm := cTD.sub cSD
  let sdPlus := s.add d
  let cSDp := cosB sdPlus
  let Dp := cTD.sub cSDp
  let (logDm, logDmOk) := evalLogScaled Dm logDmRed kDm
  let (logDp, logDpOk) := evalLogScaled Dp logDpRed kDp
  let logReg := logN.sub logDm
  let gpsSubP := gps.sub p
  let fac1Reg := eNeg.mul gpsSubP
  let fac2Reg := t.add logReg
  let valReg := fac1Reg.mul fac2Reg
  let logRef := logDp.sub logN
  let gpsAddP := gps.add p
  let fac1Ref := eNeg.mul gpsAddP
  let fac2Ref := logRef.sub t
  let valRef := fac1Ref.mul fac2Ref
  let val := valReg.add valRef
  let ok1 :=
    profOk &&
    decide (BBias < s.lo) && decide (s.hi ≤ BBias + 2 ^ 57) &&
    decide (BBias - 2 ^ 59 ≤ gs.lo) && decide (gs.hi ≤ BBias + 2 ^ 59) &&
    negSafeB gs && expRangeOk gs.neg &&
    mulSafeB q q && mulSafeB q2 halfAdd2m52B && addSafeB q2Term halfSub2m52B && invPosSafeB N2 &&
    logSOk && mulSafeB twoB logS && logN2Ok && addSafeB logN2 twoLogS
  let ok2 :=
    subSafeB t gs && expRangeOk td &&
    subSafeB s d && cosRangeOk sd && subSafeB cTD cSD && invPosSafeB Dm &&
    addSafeB s d && cosRangeOk sdPlus && subSafeB cTD cSDp && invPosSafeB Dp &&
    logDmOk && logDpOk
  let ok3 :=
    subSafeB logN logDm && subSafeB gps p && mulSafeB eNeg gpsSubP &&
    addSafeB t logReg && mulSafeB fac1Reg fac2Reg &&
    subSafeB logDp logN && addSafeB gps p && mulSafeB eNeg gpsAddP &&
    subSafeB logRef t && mulSafeB fac1Ref fac2Ref &&
    addSafeB valReg valRef
  (val, ok1 && ok2 && ok3)

theorem encloses_evalFullTraceSmallSRun
    {d t p s logArgRed logSRed logN2Red logDmRed logDpRed : BInt} {kArg kS kN2 kDm kDp : ℕ}
    {dv tv pv sv : ℝ}
    (hd : d.Encloses dv) (ht : t.Encloses tv) (hp : p.Encloses pv) (hs : s.Encloses sv)
    (hsv : sv ∈ Ioo (0 : ℝ) Real.pi)
    (hok : (evalFullTraceSmallSRun d t p s logArgRed logSRed logN2Red logDmRed logDpRed
      kArg kS kN2 kDm kDp).2 = true) :
    (evalFullTraceSmallSRun d t p s logArgRed logSRed logN2Red logDmRed logDpRed
      kArg kS kN2 kDm kDp).1.Encloses (realFullTrace dv tv pv sv) := by
  unfold evalFullTraceSmallSRun at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hok1, hok2⟩, hok3⟩ := hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprof, _hsPos⟩, hsHi⟩, hgsLo⟩, hgsHi⟩,
    hneg⟩, hexp⟩, hq2⟩, hq2m⟩, hN2add⟩, hN2pos⟩,
    hlogSOk⟩, h2logS⟩, hlogN2Ok⟩, hlogNadd⟩ := hok1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htd, hctd⟩, hsd⟩, hcsd⟩, hsubDm⟩, hDmPos⟩,
    hsdp⟩, hcsdp⟩, hsubDp⟩, hDpPos⟩, hlogDmOk⟩, hlogDpOk⟩ := hok2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsubLogReg, hgpsSub⟩, hfac1Reg⟩, hfac2Reg⟩, hmulReg⟩,
    hsubLogRef⟩, hgpsAdd⟩, hfac1Ref⟩, hfac2Ref⟩, hmulRef⟩, haddTot⟩ := hok3
  obtain ⟨hgs, hgps, hq⟩ := encloses_evalProfileSlopeQScaledRun hs hsv hprof
  set gsB := (evalProfileSlopeQScaledRun s logArgRed kArg).1.1
  set gpsB := (evalProfileSlopeQScaledRun s logArgRed kArg).1.2.1
  set qB := (evalProfileSlopeQScaledRun s logArgRed kArg).1.2.2
  set N2B := ((qB.mul qB).mul halfAdd2m52B).add halfSub2m52B
  set DmB := (coshB (t.sub gsB)).sub (cosB (s.sub d))
  set DpB := (coshB (t.sub gsB)).sub (cosB (s.add d))
  have hsv_le : sv ≤ (2 : ℝ) ^ (-23 : ℤ) := by
    refine hs.2.trans ?_
    unfold toReal
    have h1 : (s.hi : ℝ) ≤ (BBias : ℝ) + (2 : ℝ) ^ 57 := by exact_mod_cast hsHi
    have h2 : (BScale : ℝ) = (2 : ℝ) ^ 80 := by unfold BScale; norm_num
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : (2 : ℝ) ^ (-23 : ℤ) * (2 : ℝ) ^ 80 = (2 : ℝ) ^ 57 := by norm_num
    linarith
  have hgv_abs : |initialNewtonProfile sv| ≤ (2 : ℝ) ^ (-21 : ℤ) := by
    rw [abs_le]
    have h2 : (BScale : ℝ) = (2 : ℝ) ^ 80 := by unfold BScale; norm_num
    have h3 : (2 : ℝ) ^ (-21 : ℤ) * (2 : ℝ) ^ 80 = (2 : ℝ) ^ 59 := by norm_num
    constructor
    · refine le_trans ?_ hgs.1
      unfold toReal
      have hsub : (BBias : ℝ) - (2 : ℝ) ^ 59 ≤ (gsB.lo : ℝ) := by
        have hle : 2 ^ 59 ≤ BBias := by norm_num [BBias]
        have := Nat.cast_le (α := ℝ).mpr hgsLo
        rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat] at this
      rw [h2, le_div_iff₀ (by positivity)]; linarith
    · refine hgs.2.trans ?_
      unfold toReal
      have hhi : (gsB.hi : ℝ) ≤ (BBias : ℝ) + (2 : ℝ) ^ 59 := by exact_mod_cast hgsHi
      rw [h2, div_le_iff₀ (by positivity)]; linarith
  have hcos_bd := one_sub_cos_div_sq_bounds hsv.1 hsv_le
  have hcosh_bd := cosh_sub_one_div_sq_bounds hgv_abs
  have hHalfSub : halfSub2m52B.Encloses ((1 - Real.cos sv) / sv ^ 2) := by
    constructor
    · have hlo : toReal halfSub2m52B.lo = 1 / 2 - (2 : ℝ) ^ (-42 : ℤ) := by
        unfold halfSub2m52B toReal BScale BBias; norm_num
      rw [hlo]; exact hcos_bd.1
    · have hhi : toReal halfSub2m52B.hi = 1 / 2 := by
        unfold halfSub2m52B toReal BScale BBias; norm_num
      rw [hhi]; exact hcos_bd.2
  have hq_sq : (qB.mul qB).Encloses ((initialNewtonProfile sv / sv) ^ 2) := by
    rw [pow_two]; exact encloses_mul_of_true hq hq hq2
  have hCoshDiv : ((qB.mul qB).mul halfAdd2m52B).Encloses
      ((Real.cosh (initialNewtonProfile sv) - 1) / sv ^ 2) := by
    by_cases hg0 : initialNewtonProfile sv = 0
    · have hzero : (Real.cosh (initialNewtonProfile sv) - 1) / sv ^ 2 =
          (initialNewtonProfile sv / sv) ^ 2 * (1 / 2) := by
        rw [hg0, Real.cosh_zero]; simp
      rw [hzero]
      have hhalf : halfAdd2m52B.Encloses (1 / 2 : ℝ) := by
        constructor <;> (unfold halfAdd2m52B toReal BScale BBias; norm_num)
      exact encloses_mul_of_true hq_sq hhalf hq2m
    · have hratio : (Real.cosh (initialNewtonProfile sv) - 1) / sv ^ 2 =
          (initialNewtonProfile sv / sv) ^ 2 * ((Real.cosh (initialNewtonProfile sv) - 1) / (initialNewtonProfile sv) ^ 2) := by
        field_simp [hsv.1.ne', hg0]; ring
      rw [hratio]
      have hg2_pos : 0 < (initialNewtonProfile sv) ^ 2 := sq_pos_of_ne_zero hg0
      have hfac : halfAdd2m52B.Encloses ((Real.cosh (initialNewtonProfile sv) - 1) / (initialNewtonProfile sv) ^ 2) := by
        constructor
        · have hlo : toReal halfAdd2m52B.lo = 1 / 2 := by
            unfold halfAdd2m52B toReal BScale BBias; norm_num
          rw [hlo, le_div_iff₀ hg2_pos]; linarith [hcosh_bd.1]
        · have hhi : toReal halfAdd2m52B.hi = 1 / 2 + (2 : ℝ) ^ (-42 : ℤ) := by
            unfold halfAdd2m52B toReal BScale BBias; norm_num
          rw [hhi, div_le_iff₀ hg2_pos]; exact hcosh_bd.2
      exact encloses_mul_of_true hq_sq hfac hq2m
  have hN2_eq : kernelN sv (initialNewtonProfile sv) / sv ^ 2 =
      (Real.cosh (initialNewtonProfile sv) - 1) / sv ^ 2 + (1 - Real.cos sv) / sv ^ 2 := by
    unfold kernelN; ring
  have hN2 : N2B.Encloses (kernelN sv (initialNewtonProfile sv) / sv ^ 2) := by
    rw [hN2_eq]
    exact encloses_add_of_true hCoshDiv hHalfSub hN2add
  have hN2_pos := pos_of_invPosSafeB hN2 hN2pos
  have hN_pos : 0 < kernelN sv (initialNewtonProfile sv) := by
    have hs2 : 0 < sv ^ 2 := sq_pos_of_pos hsv.1
    have := mul_pos hN2_pos hs2
    rwa [div_mul_cancel₀ _ hs2.ne'] at this
  have hlogN2 := encloses_evalLogScaled hN2 hlogN2Ok
  have hlogS := encloses_evalLogScaled hs hlogSOk
  have h2logS_enc := encloses_mul_of_true encloses_twoB hlogS h2logS
  have hlogN : ((evalLogScaled N2B logN2Red kN2).1.add (twoB.mul (evalLogScaled s logSRed kS).1)).Encloses
      (Real.log (kernelN sv (initialNewtonProfile sv))) := by
    have heq : Real.log (kernelN sv (initialNewtonProfile sv) / sv ^ 2) + 2 * Real.log sv =
        Real.log (kernelN sv (initialNewtonProfile sv)) := by
      rw [Real.log_div hN_pos.ne' (sq_pos_of_pos hsv.1).ne', Real.log_pow]; push_cast; ring
    rw [← heq]
    exact encloses_add_of_true hlogN2 h2logS_enc hlogNadd
  have heNeg := (encloses_expB_of_range (encloses_neg_of_true hgs hneg) hexp).1
  have hcTD : (coshB (t.sub gsB)).Encloses (Real.cosh (tv - initialNewtonProfile sv)) :=
    encloses_coshB_of_range (encloses_sub_of_true ht hgs htd) hctd
  have hDm : DmB.Encloses (kernelDminus dv tv sv (initialNewtonProfile sv)) := by
    unfold kernelDminus
    exact encloses_sub_of_true hcTD (encloses_cosB_of_range (encloses_sub_of_true hs hd hsd) hcsd) hsubDm
  have hDp : DpB.Encloses (kernelDplus dv tv sv (initialNewtonProfile sv)) := by
    unfold kernelDplus
    exact encloses_sub_of_true hcTD (encloses_cosB_of_range (encloses_add_of_true hs hd hsdp) hcsdp) hsubDp
  have hDm_pos := pos_of_invPosSafeB hDm hDmPos
  have hDp_pos := pos_of_invPosSafeB hDp hDpPos
  have hlogDm := encloses_evalLogScaled hDm hlogDmOk
  have hlogDp := encloses_evalLogScaled hDp hlogDpOk
  have hlogReg := encloses_sub_of_true hlogN hlogDm hsubLogReg
  have hlogRef := encloses_sub_of_true hlogDp hlogN hsubLogRef
  have hReg : ((expB gsB.neg).mul (gpsB.sub p)).mul
        (t.add (((evalLogScaled N2B logN2Red kN2).1.add (twoB.mul (evalLogScaled s logSRed kS).1)).sub
          (evalLogScaled DmB logDmRed kDm).1)) |>.Encloses
      (realRegTrace dv tv pv sv) := by
    rw [realRegTrace_eq_exp_log hsv hN_pos.le hDm_pos.le]
    exact encloses_mul_of_true
      (encloses_mul_of_true heNeg (encloses_sub_of_true hgps hp hgpsSub) hfac1Reg)
      (encloses_add_of_true ht hlogReg hfac2Reg) hmulReg
  have hRef : ((expB gsB.neg).mul (gpsB.add p)).mul
        (((evalLogScaled DpB logDpRed kDp).1.sub
          ((evalLogScaled N2B logN2Red kN2).1.add (twoB.mul (evalLogScaled s logSRed kS).1))).sub t) |>.Encloses
      (realReflectedTrace dv tv pv sv) := by
    unfold realReflectedTrace
    exact encloses_mul_of_true
      (encloses_mul_of_true heNeg (encloses_add_of_true hgps hp hgpsAdd) hfac1Ref)
      (encloses_sub_of_true hlogRef ht hfac2Ref) hmulRef
  unfold realFullTrace
  exact encloses_add_of_true hReg hRef haddTot

#print axioms encloses_ln2B
#print axioms encloses_evalLogScaled
#print axioms encloses_evalProfileSlopeQScaledRun
#print axioms encloses_evalFullTraceScaledRun
#print axioms encloses_evalFullTraceSmallSRun

end BInt
end VortexM2
