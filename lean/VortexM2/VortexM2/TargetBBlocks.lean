import VortexM2.TargetBCellBridge
namespace VortexM2.BInt

/-- A checkpoint in the computation, independent of the analytic error bound. -/
abbrev GaussState := BInt × Bool

def fullCellNode (c : FullCellData) : Fin 32 → BInt → BInt × Bool :=
    if c.smallS then
      fun i sB =>
        evalFullTraceSmallSRun targetB_dB targetB_tB targetB_pB sB
          (c.logArgReds.getD i.val zero)
          (c.logSReds.getD i.val zero)
          (c.logNReds.getD i.val zero)
          (c.logDmReds.getD i.val zero)
          (c.logDpReds.getD i.val zero)
          (c.kArgs.getD i.val 0)
          (c.kSs.getD i.val 0)
          (c.kNs.getD i.val 0)
          (c.kDms.getD i.val 0)
          (c.kDps.getD i.val 0)
    else
      fun i sB =>
        evalFullTraceScaledRun targetB_dB targetB_tB targetB_pB sB
          (c.logArgReds.getD i.val zero)
          (c.logNReds.getD i.val zero)
          (c.logDmReds.getD i.val zero)
          (c.logDpReds.getD i.val zero)
          (c.kArgs.getD i.val 0)
          (c.kNs.getD i.val 0)
          (c.kDms.getD i.val 0)
          (c.kDps.getD i.val 0)

def fullCellStep (c : FullCellData) (st : BInt × Bool) (i : Fin 32) : BInt × Bool :=
    let twoX := twoB.mul (gauss32NodeB i)
    let twoXm1 := twoX.sub one
    let hOff := c.hB.mul twoXm1
    let s := c.mB.add hOff
    let (f, fOk) := fullCellNode c i s
    let term := (gauss32WeightB i).mul f
    let acc' := st.1.add term
    let ok' := st.2 &&
      mulSafeB twoB (gauss32NodeB i) && subSafeB twoX one &&
      mulSafeB c.hB twoXm1 && addSafeB c.mB hOff &&
      fOk && mulSafeB (gauss32WeightB i) f && addSafeB st.1 term
    (acc', ok')

def fullCellBlock (c : FullCellData) (offset : Nat) (st : GaussState) : GaussState :=
  (((List.finRange 32).drop offset).take 4).foldl (fullCellStep c) st

def finishCell (c : FullCellData) (st : GaussState) : GaussState :=
  let twoH := twoB.mul c.hB
  (twoH.mul st.1, admissibleRatCellCheck c.a c.b &&
    enclosesRatCheck c.mB ((c.a + c.b) / 2) &&
    enclosesRatCheck c.hB ((c.b - c.a) / 2) &&
    (mulSafeB twoB c.hB && st.2 && mulSafeB twoH st.1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- These equalities are about an actual fold, so a false checkpoint cannot skip a node. -/
theorem run_by_blocks {c : FullCellData} {s1 s2 s3 s4 s5 s6 s7 s8 v : GaussState}
    (h1 : fullCellBlock c 0 (zero, true) = s1)
    (h2 : fullCellBlock c 4 s1 = s2)
    (h3 : fullCellBlock c 8 s2 = s3)
    (h4 : fullCellBlock c 12 s3 = s4)
    (h5 : fullCellBlock c 16 s4 = s5)
    (h6 : fullCellBlock c 20 s5 = s6)
    (h7 : fullCellBlock c 24 s6 = s7)
    (h8 : fullCellBlock c 28 s7 = s8)
    (hf : finishCell c s8 = v) : evalFullCellRun c = v := by
  have hfull : evalFullCellRun c = finishCell c ((List.finRange 32).foldl (fullCellStep c) (zero, true)) := by
    unfold evalFullCellRun evalGauss32Run finishCell fullCellStep fullCellNode
    rfl
  have split : List.finRange 32 =
      ((List.finRange 32).drop 0).take 4 ++
      ((List.finRange 32).drop 4).take 4 ++
      ((List.finRange 32).drop 8).take 4 ++
      ((List.finRange 32).drop 12).take 4 ++
      ((List.finRange 32).drop 16).take 4 ++
      ((List.finRange 32).drop 20).take 4 ++
      ((List.finRange 32).drop 24).take 4 ++
      ((List.finRange 32).drop 28).take 4 := by decide +kernel
  have he : evalFullCellRun c = finishCell c (
    fullCellBlock c 28 (fullCellBlock c 24 (fullCellBlock c 20 (fullCellBlock c 16 (fullCellBlock c 12 (fullCellBlock c 8 (fullCellBlock c 4 (fullCellBlock c 0 ((zero, true)))))))))) := by
    rw [hfull, split]
    simp only [List.foldl_append, fullCellBlock]
  rw [he, h1, h2, h3, h4, h5, h6, h7, h8, hf]


/-- Summation over checked results only. Keep kernel reduction of the final sum
independent of the full quadrature expressions. -/
def accumulate : List (ℚ × ℚ × BInt) → ℚ → BInt → BInt × ℚ × Bool
  | [], cur, acc => (acc, cur, true)
  | (a, b, v) :: xs, cur, acc =>
    if decide (a = cur) && true && addSafeB acc v then
      accumulate xs b (acc.add v)
    else (zero, cur, false)

inductive CellResults : List FullCellData → List (ℚ × ℚ × BInt) → Prop where
  | nil : CellResults [] []
  | cons {c : FullCellData} {v : BInt} {cs vs}
      (hc : evalFullCellRun c = (v, true)) (tail : CellResults cs vs) :
      CellResults (c :: cs) ((c.a, c.b, v) :: vs)

theorem CellResults.eq {cs vs} (h : CellResults cs vs) (cur : ℚ) (acc : BInt) :
    evalRatBatchLoop cs cur acc = accumulate vs cur acc := by
  induction h generalizing cur acc with
  | nil => rfl
  | cons hc _ ih =>
    rw [evalRatBatchLoop, hc, accumulate]
    simp only [ih]

def checkSum (a b : ℚ) (vs : List (ℚ × ℚ × BInt)) (out : BInt) : Bool :=
  let (x, stop, ok) := accumulate vs a zero
  decide (a ≤ b) && ok && decide (stop = b) && padCheck x out (ratBatchPadUnits a b)

theorem CellResults.verify {cs vs} (h : CellResults cs vs) {a b : ℚ} {out : BInt}
    (hx : checkSum a b vs out = true) : verifyRatBatch a b cs out = true := by
  unfold verifyRatBatch
  rw [h.eq]
  exact hx

#print axioms run_by_blocks
#print axioms CellResults.verify
end VortexM2.BInt
