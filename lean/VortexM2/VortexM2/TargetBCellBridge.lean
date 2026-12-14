import VortexM2.TargetBGaussAnalytic
import VortexM2.FastBiasedLogScaled

open Set Finset MeasureTheory
namespace VortexM2
namespace BInt

/-! ### Target B Observation Node `L = 11 / 10` Constants and Sound Enclosures -/

noncomputable def targetB_d : ℝ := Real.pi * Real.exp (1 - (11 / 10 : ℝ))

def targetB_negTenth : BInt :=
  ⟨1329227995784794980321845597362873958, 1329227995784794980321845597362873959⟩

def targetB_dB : BInt :=
  ⟨1329227995788352402413875450702608134, 1329227995788352402413875450702609053⟩

def targetB_logArgObsW : BInt :=
  ⟨1329227995784904875098810712013060837, 1329227995784904875098810712013064837⟩

def targetB_tB : BInt :=
  ⟨1329227995788344933894811766615123915, 1329227995788344933894811766615258059⟩

def targetB_pB : BInt :=
  ⟨1329227995785080510401655031707142926, 1329227995785080510401655031707487652⟩

def targetB_d_lo : ℚ := 3200517511058962 / 2 ^ 50
def targetB_d_hi : ℚ := 3200517511058963 / 2 ^ 50
def targetB_pi_lo : ℚ := 3537118876014220 / 2 ^ 50

/-- Decidable check that `q ≤ x.lo` (so `(q : ℝ) ≤ v` whenever `x.Encloses v`). -/
def ratLeLoCheck (q : ℚ) (x : BInt) : Bool :=
  decide (q.num * (BScale : ℤ) ≤ ((x.lo : ℤ) - (BBias : ℤ)) * (q.den : ℤ))

/-- Decidable check that `x.hi ≤ q` (so `v ≤ (q : ℝ)` whenever `x.Encloses v`). -/
def hiLeRatCheck (x : BInt) (q : ℚ) : Bool :=
  decide (((x.hi : ℤ) - (BBias : ℤ)) * (q.den : ℤ) ≤ q.num * (BScale : ℤ))

theorem rat_le_of_encloses {x : BInt} {q : ℚ} {v : ℝ}
    (hx : x.Encloses v) (h : ratLeLoCheck q x = true) : (q : ℝ) ≤ v := by
  unfold ratLeLoCheck at h
  simp only [decide_eq_true_eq] at h
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
  have h1 : (q.num : ℝ) * (BScale : ℝ) ≤ (((x.lo : ℤ) - (BBias : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
    exact_mod_cast h
  push_cast at h1
  have hle : (q : ℝ) ≤ toReal x.lo := by
    unfold toReal
    rw [hq, div_le_div_iff₀ hden hS]
    linarith
  exact hle.trans hx.1

theorem le_rat_of_encloses {x : BInt} {q : ℚ} {v : ℝ}
    (hx : x.Encloses v) (h : hiLeRatCheck x q = true) : v ≤ (q : ℝ) := by
  unfold hiLeRatCheck at h
  simp only [decide_eq_true_eq] at h
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
  have h1 : (((x.hi : ℤ) - (BBias : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (BScale : ℝ) := by
    exact_mod_cast h
  push_cast at h1
  have hle : toReal x.hi ≤ (q : ℝ) := by
    unfold toReal
    rw [hq, div_le_div_iff₀ hS hden]
    linarith
  exact hx.2.trans hle

theorem targetB_dB_encloses : targetB_dB.Encloses targetB_d := by
  have hneg : targetB_negTenth.Encloses (1 - (11 / 10 : ℝ)) := by
    have hq : targetB_negTenth.Encloses ((-1 / 10 : ℚ) : ℝ) :=
      encloses_of_ratCheck (by decide +kernel)
    simpa [show ((-1 / 10 : ℚ) : ℝ) = 1 - (11 / 10 : ℝ) by norm_num] using hq
  have hexp : (expB targetB_negTenth).Encloses (Real.exp (1 - (11 / 10 : ℝ))) :=
    encloses_expB hneg (by decide +kernel)
  have hmul : (piB.mul (expB targetB_negTenth)).Encloses targetB_d := by
    unfold targetB_d
    exact encloses_mul_of_true piB_sound hexp (by decide +kernel)
  have heq : targetB_dB = piB.mul (expB targetB_negTenth) := by decide +kernel
  rwa [heq]

theorem targetB_d_lo_le : (targetB_d_lo : ℝ) ≤ targetB_d :=
  rat_le_of_encloses targetB_dB_encloses (by decide +kernel)

theorem targetB_d_le_hi : targetB_d ≤ (targetB_d_hi : ℝ) :=
  le_rat_of_encloses targetB_dB_encloses (by decide +kernel)

theorem targetB_pi_lo_le : (targetB_pi_lo : ℝ) ≤ Real.pi :=
  rat_le_of_encloses piB_sound (by decide +kernel)

theorem targetB_d_mem_Icc : targetB_d ∈ Icc (5 / 2 : ℝ) 3 := by
  have h1 : (5 / 2 : ℝ) ≤ (targetB_d_lo : ℝ) := by unfold targetB_d_lo; norm_num
  have h2 : (targetB_d_hi : ℝ) ≤ 3 := by unfold targetB_d_hi; norm_num
  exact ⟨h1.trans targetB_d_lo_le, targetB_d_le_hi.trans h2⟩

theorem targetB_d_mem_Ioo : targetB_d ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨by linarith [targetB_d_mem_Icc.1], by linarith [targetB_d_mem_Icc.2, Real.pi_gt_d2]⟩

private theorem targetB_obs_prof_ok :
    (evalProfileAndSlopeRun targetB_dB targetB_logArgObsW).2 = true := by
  decide +kernel

theorem targetB_tB_encloses : targetB_tB.Encloses (initialNewtonProfile targetB_d) := by
  have heq : targetB_tB = (evalProfileAndSlopeRun targetB_dB targetB_logArgObsW).1.1 := by
    decide +kernel
  rw [heq]
  exact (encloses_evalProfileAndSlopeRun targetB_dB_encloses targetB_d_mem_Ioo targetB_obs_prof_ok).1

theorem targetB_pB_encloses : targetB_pB.Encloses (deriv initialNewtonProfile targetB_d) := by
  have heq : targetB_pB = (evalProfileAndSlopeRun targetB_dB targetB_logArgObsW).1.2 := by
    decide +kernel
  rw [heq]
  exact (encloses_evalProfileAndSlopeRun targetB_dB_encloses targetB_d_mem_Ioo targetB_obs_prof_ok).2

/-! ### Decidable Admissibility Check for Rational-Endpoint Cells -/

def admissibleRatCellCheck (a b : ℚ) : Bool :=
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let leftSide : Bool := decide (m ≤ targetB_d_lo)
  let rightSide : Bool := decide (targetB_d_hi ≤ m)
  let mdLb : ℚ := if m ≤ targetB_d_lo then targetB_d_lo - m else m - targetB_d_hi
  decide (0 < h) &&
  decide ((1 : ℚ) / 2 ^ 50 ≤ a) &&
  decide (b ≤ targetB_pi_lo) &&
  decide (h ≤ 1 / 140) &&
  decide (6 * h ≤ m) &&
  (leftSide || rightSide) &&
  decide (12 * h ≤ mdLb) &&
  decide ((1 : ℚ) / 2 ^ 40 ≤ mdLb) &&
  (decide (1 / 2 < m - 5 * h / 4) || decide (m + 5 * h / 4 ≤ 1 / 100) || decide (16 * h ≤ m)) &&
  (decide (m + 5 * h / 4 ≤ 1 / 2) || decide (5 / 2 ≤ m - 5 * h / 4) ||
    decide (5 * h / 4 + 3 / 10 ≤ mdLb) || decide (45 * h ≤ mdLb)) &&
  (decide (m + 5 * h / 4 < 5 / 2) || decide (h ≤ 1 / 200))

theorem admissibleFullCell_of_ratCheck {a b : ℚ} (hchk : admissibleRatCellCheck a b = true) :
    AdmissibleFullCell targetB_d (((a + b) / 2 : ℚ) : ℝ) (((b - a) / 2 : ℚ) : ℝ) := by
  unfold admissibleRatCellCheck at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, ha50⟩, hbpi⟩, hh140⟩, h6m⟩, hside⟩, h12d⟩, hmd40⟩, hms⟩, hmb⟩, hhi⟩ := hchk
  set m : ℚ := (a + b) / 2
  set h : ℚ := (b - a) / 2
  have hm_sub : (m : ℝ) - (h : ℝ) = (a : ℝ) := by
    have : m - h = a := by dsimp [m, h]; ring
    exact_mod_cast this
  have hm_add : (m : ℝ) + (h : ℝ) = (b : ℝ) := by
    have : m + h = b := by dsimp [m, h]; ring
    exact_mod_cast this
  have hmd_lb : ((if m ≤ targetB_d_lo then targetB_d_lo - m else m - targetB_d_hi : ℚ) : ℝ) ≤
      |(m : ℝ) - targetB_d| := by
    rcases hside with hL | hR
    · rw [if_pos hL]
      have hL' : (m : ℝ) ≤ (targetB_d_lo : ℝ) := by exact_mod_cast hL
      have hle : (m : ℝ) ≤ targetB_d := hL'.trans targetB_d_lo_le
      rw [abs_of_nonpos (by linarith), Rat.cast_sub]
      linarith [targetB_d_lo_le]
    · have hnotL : ¬ (m ≤ targetB_d_lo) := by
        intro hL
        have hlt : targetB_d_lo < targetB_d_hi := by unfold targetB_d_lo targetB_d_hi; norm_num
        linarith
      rw [if_neg hnotL]
      have hR' : (targetB_d_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR
      have hge : targetB_d ≤ (m : ℝ) := targetB_d_le_hi.trans hR'
      rw [abs_of_nonneg (by linarith), Rat.cast_sub]
      linarith [targetB_d_le_hi]
  refine ⟨by exact_mod_cast hh, ?_, ?_, by have := (Rat.cast_le (K := ℝ)).mpr hh140; push_cast at this; exact this, by have := (Rat.cast_le (K := ℝ)).mpr h6m; push_cast at this; exact this,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm_sub]
    have ha' : (((1 : ℚ) / 2 ^ 50 : ℚ) : ℝ) ≤ (a : ℝ) := (Rat.cast_le (K := ℝ)).mpr ha50
    have hpow : (2 : ℝ) ^ (-50 : ℤ) = (((1 : ℚ) / 2 ^ 50 : ℚ) : ℝ) := by norm_num
    rw [hpow]; exact ha'
  · rw [hm_add]
    have hb' : (b : ℝ) ≤ (targetB_pi_lo : ℝ) := (Rat.cast_le (K := ℝ)).mpr hbpi
    exact hb'.trans targetB_pi_lo_le
  · have h12' : 12 * (h : ℝ) ≤ ((if m ≤ targetB_d_lo then targetB_d_lo - m else m - targetB_d_hi : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr h12d; push_cast at this; exact this
    exact h12'.trans hmd_lb
  · have h40' : (((1 : ℚ) / 2 ^ 40 : ℚ) : ℝ) ≤
        ((if m ≤ targetB_d_lo then targetB_d_lo - m else m - targetB_d_hi : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hmd40
    have hpow : (2 : ℝ) ^ (-40 : ℤ) = (((1 : ℚ) / 2 ^ 40 : ℚ) : ℝ) := by norm_num
    rw [hpow]; exact h40'.trans hmd_lb
  · intro h1 h2
    rcases hms with (h1' | h2') | h16
    · have := (Rat.cast_lt (K := ℝ)).mpr h1'; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).mpr h2'; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).mpr h16; push_cast at this; exact this
  · intro h1 h2
    rcases hmb with ((h1' | h2') | h3') | h45
    · have := (Rat.cast_le (K := ℝ)).mpr h1'; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).mpr h2'; push_cast at this; linarith
    · left
      have h3r := (Rat.cast_le (K := ℝ)).mpr h3'; push_cast at h3r
      exact h3r.trans hmd_lb
    · right
      have h45r := (Rat.cast_le (K := ℝ)).mpr h45; push_cast at h45r
      exact h45r.trans hmd_lb
  · intro h1
    rcases hhi with h1' | h200
    · have := (Rat.cast_lt (K := ℝ)).mpr h1'; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).mpr h200; push_cast at this; exact this

/-! ### Batch Cell Certification for Contiguous Rational-Endpoint Subintervals -/

structure FullCellData where
  a : ℚ
  b : ℚ
  mB : BInt
  hB : BInt
  smallS : Bool
  logArgReds : List BInt
  logNReds : List BInt
  logDmReds : List BInt
  logDpReds : List BInt
  logSReds : List BInt
  kArgs : List ℕ
  kNs : List ℕ
  kDms : List ℕ
  kDps : List ℕ
  kSs : List ℕ

/-- Pad check: if `xB.Encloses x`, `|y - x| ≤ padUnits / BScale`, and `padCheck xB outB padUnits`,
then `outB.Encloses y`. -/
def padCheck (xB outB : BInt) (padUnits : ℕ) : Bool :=
  decide (padUnits ≤ xB.lo ∧ outB.lo + padUnits ≤ xB.lo ∧ xB.hi + padUnits ≤ outB.hi)

theorem encloses_of_padCheck {xB outB : BInt} {padUnits : ℕ} {x y E : ℝ}
    (hx : xB.Encloses x) (hxy : |y - x| ≤ E) (hE : E ≤ (padUnits : ℝ) / (BScale : ℝ))
    (hchk : padCheck xB outB padUnits = true) : outB.Encloses y := by
  unfold padCheck at hchk
  simp only [decide_eq_true_eq] at hchk
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  have hlo_nat : (outB.lo : ℝ) + (padUnits : ℝ) ≤ (xB.lo : ℝ) := by exact_mod_cast hchk.2.1
  have hhi_nat : (xB.hi : ℝ) + (padUnits : ℝ) ≤ (outB.hi : ℝ) := by exact_mod_cast hchk.2.2
  have hlo : toReal outB.lo ≤ toReal xB.lo - (padUnits : ℝ) / (BScale : ℝ) := by
    unfold toReal
    rw [← sub_div, div_le_div_iff_of_pos_right hS]
    linarith
  have hhi : toReal xB.hi + (padUnits : ℝ) / (BScale : ℝ) ≤ toReal outB.hi := by
    unfold toReal
    rw [← add_div, div_le_div_iff_of_pos_right hS]
    linarith
  have habs := abs_le.mp hxy
  exact ⟨by linarith [hx.1, habs.1, hE, hlo], by linarith [hx.2, habs.2, hE, hhi]⟩

/-- Evaluate a single `FullCellData` at `(targetB_dB, targetB_tB, targetB_pB)`. -/
def evalFullCellRun (c : FullCellData) : BInt × Bool :=
  let evalNode : Fin 32 → BInt → BInt × Bool :=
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
  let gRes := evalGauss32Run c.mB c.hB evalNode
  let ok :=
    admissibleRatCellCheck c.a c.b &&
    enclosesRatCheck c.mB ((c.a + c.b) / 2) &&
    enclosesRatCheck c.hB ((c.b - c.a) / 2) &&
    gRes.2
  (gRes.1, ok)

/-- Sum Gauss-32 quadrature enclosures over a contiguous list of cells from `cur` to `bEnd`. -/
def evalRatBatchLoop (cells : List FullCellData) (cur : ℚ) (acc : BInt) : BInt × ℚ × Bool :=
  match cells with
  | [] => (acc, cur, true)
  | c :: rest =>
    let (v, ok) := evalFullCellRun c
    if decide (c.a = cur) && ok && addSafeB acc v then
      evalRatBatchLoop rest c.b (acc.add v)
    else
      (zero, cur, false)

/-- Analytic Gauss-32 error constant in `BScale = 2^80` units per unit interval length:
`(8 / 2^64) * 200000 * 2^80 = 8 * 200000 * 2^16 = 104857600000`. -/
def gauss32ErrPerUnitLen : ℕ := 104857600000

def ratBatchPadUnits (a0 bEnd : ℚ) : ℕ :=
  let len := bEnd - a0
  (len.num.toNat * gauss32ErrPerUnitLen) / len.den + 1

def verifyRatBatch (a0 bEnd : ℚ) (cells : List FullCellData) (outB : BInt) : Bool :=
  let (sumB, endPt, ok) := evalRatBatchLoop cells a0 zero
  decide (a0 ≤ bEnd) &&
  ok &&
  decide (endPt = bEnd) &&
  padCheck sumB outB (ratBatchPadUnits a0 bEnd)

private theorem ratBatch_loop_sound :
    ∀ (cells : List FullCellData) (cur : ℚ) (acc : BInt) (accVal : ℝ),
      (0 : ℝ) ≤ (cur : ℝ) →
      (cur : ℝ) ≤ Real.pi →
      acc.Encloses accVal →
      (evalRatBatchLoop cells cur acc).2.2 = true →
      let res := evalRatBatchLoop cells cur acc
      ∃ qSum : ℝ,
        res.1.Encloses (accVal + qSum) ∧
        (cur : ℝ) ≤ (res.2.1 : ℝ) ∧
        (res.2.1 : ℝ) ≤ Real.pi ∧
        |(∫ s in (cur : ℝ)..(res.2.1 : ℝ),
            realFullTrace targetB_d (initialNewtonProfile targetB_d)
              (deriv initialNewtonProfile targetB_d) s) - qSum| ≤
          ((res.2.1 : ℝ) - (cur : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) := by
  intro cells
  induction cells with
  | nil =>
    intro cur acc accVal _ hcurPi hacc _
    refine ⟨0, ?_, le_rfl, hcurPi, ?_⟩
    · simpa [evalRatBatchLoop] using hacc
    · simp [evalRatBatchLoop]
  | cons c rest ih =>
    intro cur acc accVal _ _ hacc hok
    unfold evalRatBatchLoop at hok ⊢
    dsimp only at hok ⊢
    by_cases hcond : (decide (c.a = cur) && (evalFullCellRun c).2 && addSafeB acc (evalFullCellRun c).1) = true
    · rw [if_pos hcond] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hca, hcellOk⟩, haddOk⟩ := hcond
      have hcellOk' := hcellOk
      unfold evalFullCellRun at hcellOk'
      dsimp only at hcellOk'
      simp only [Bool.and_eq_true] at hcellOk'
      obtain ⟨⟨⟨hadm, hmChk⟩, hhChk⟩, hgOk⟩ := hcellOk'
      have hAdm := admissibleFullCell_of_ratCheck hadm
      set m : ℝ := (((c.a + c.b) / 2 : ℚ) : ℝ)
      set h : ℝ := (((c.b - c.a) / 2 : ℚ) : ℝ)
      have hmEnc : c.mB.Encloses m := encloses_of_ratCheck hmChk
      have hhEnc : c.hB.Encloses h := encloses_of_ratCheck hhChk
      have hma : m - h = (c.a : ℝ) := by dsimp [m, h]; push_cast; ring
      have hmb : m + h = (c.b : ℝ) := by dsimp [m, h]; push_cast; ring
      have h2h : 2 * h = (c.b : ℝ) - (c.a : ℝ) := by linarith
      have hNodes : ∀ i : Fin 32, m + h * (2 * gauss32Node i - 1) ∈ Ioo (0 : ℝ) Real.pi := by
        intro i
        have hi := gauss32Node_interior i
        have hlo : (2 : ℝ) ^ (-50 : ℤ) ≤ m - h := hAdm.2.1
        have hhi : m + h ≤ Real.pi := hAdm.2.2.1
        have hhpos : 0 < h := hAdm.1
        have h1 : m - h < m + h * (2 * gauss32Node i - 1) := by nlinarith [hi.1, hhpos]
        have h2 : m + h * (2 * gauss32Node i - 1) < m + h := by nlinarith [hi.2, hhpos]
        exact ⟨lt_of_lt_of_le (by positivity) (hlo.trans h1.le), lt_of_lt_of_le h2 hhi⟩
      have hgEnc := encloses_evalGauss32Run hmEnc hhEnc
        (if c.smallS then
          fun i sB =>
            evalFullTraceSmallSRun targetB_dB targetB_tB targetB_pB sB
              (c.logArgReds.getD i.val zero) (c.logSReds.getD i.val zero)
              (c.logNReds.getD i.val zero) (c.logDmReds.getD i.val zero)
              (c.logDpReds.getD i.val zero)
              (c.kArgs.getD i.val 0) (c.kSs.getD i.val 0)
              (c.kNs.getD i.val 0) (c.kDms.getD i.val 0) (c.kDps.getD i.val 0)
        else
          fun i sB =>
            evalFullTraceScaledRun targetB_dB targetB_tB targetB_pB sB
              (c.logArgReds.getD i.val zero) (c.logNReds.getD i.val zero)
              (c.logDmReds.getD i.val zero) (c.logDpReds.getD i.val zero)
              (c.kArgs.getD i.val 0) (c.kNs.getD i.val 0)
              (c.kDms.getD i.val 0) (c.kDps.getD i.val 0))
        (realFullTrace targetB_d (initialNewtonProfile targetB_d) (deriv initialNewtonProfile targetB_d))
        (fun i sB hsB hokI => by
          by_cases hs : c.smallS = true
          · rw [if_pos hs] at hokI ⊢
            exact encloses_evalFullTraceSmallSRun targetB_dB_encloses targetB_tB_encloses
              targetB_pB_encloses hsB (hNodes i) hokI
          · rw [if_neg hs] at hokI ⊢
            exact encloses_evalFullTraceScaledRun targetB_dB_encloses targetB_tB_encloses
              targetB_pB_encloses hsB (hNodes i) hokI)
        hgOk
      set qCell : ℝ := (2 * h) * (∑ i : Fin 32, gauss32Weight i *
        realFullTrace targetB_d (initialNewtonProfile targetB_d)
          (deriv initialNewtonProfile targetB_d) (m + h * (2 * gauss32Node i - 1)))
      have herrCell : |(∫ s in (c.a : ℝ)..(c.b : ℝ),
          realFullTrace targetB_d (initialNewtonProfile targetB_d)
            (deriv initialNewtonProfile targetB_d) s) - qCell| ≤
          ((c.b : ℝ) - (c.a : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) := by
        have h0 := realFullTrace_gauss32_error_cell targetB_d_mem_Icc hAdm
        dsimp only at h0
        rw [hma, hmb] at h0
        simpa [qCell, h2h] using h0
      have haccNew : (acc.add (evalFullCellRun c).1).Encloses (accVal + qCell) :=
        encloses_add_of_true hacc hgEnc haddOk
      have hcur_eq : (c.a : ℝ) = (cur : ℝ) := by exact_mod_cast hca
      have hca_lt_cb : (c.a : ℝ) < (c.b : ℝ) := by linarith [hAdm.1]
      have ha_pos : (0 : ℝ) < (c.a : ℝ) := lt_of_lt_of_le (by positivity) (hma ▸ hAdm.2.1)
      have hb_le_pi : (c.b : ℝ) ≤ Real.pi := hmb ▸ hAdm.2.2.1
      obtain ⟨qRest, hrestEnc, hrestLe, hrestPi, hrestErr⟩ := ih c.b (acc.add (evalFullCellRun c).1)
        (accVal + qCell) (by linarith) hb_le_pi haccNew hok
      refine ⟨qCell + qRest, ?_, by linarith, hrestPi, ?_⟩
      · simpa [add_assoc] using hrestEnc
      · set f := realFullTrace targetB_d (initialNewtonProfile targetB_d)
          (deriv initialNewtonProfile targetB_d)
        have hint1 : IntervalIntegrable f volume (cur : ℝ) (c.b : ℝ) :=
          realFullTrace_intervalIntegrable_sub targetB_d_mem_Ioo (by linarith) (by linarith) hb_le_pi
        have hint2 : IntervalIntegrable f volume (c.b : ℝ)
            ((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ) :=
          realFullTrace_intervalIntegrable_sub targetB_d_mem_Ioo (by linarith) hrestLe hrestPi
        have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        rw [← hadj, ← hcur_eq]
        have hsplit : (∫ s in (c.a : ℝ)..(c.b : ℝ), f s) +
            (∫ s in (c.b : ℝ)..((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ), f s) -
            (qCell + qRest) =
            ((∫ s in (c.a : ℝ)..(c.b : ℝ), f s) - qCell) +
            ((∫ s in (c.b : ℝ)..((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ), f s) - qRest) := by
          ring
        rw [hsplit]
        calc |((∫ s in (c.a : ℝ)..(c.b : ℝ), f s) - qCell) +
              ((∫ s in (c.b : ℝ)..((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ), f s) - qRest)|
            ≤ |(∫ s in (c.a : ℝ)..(c.b : ℝ), f s) - qCell| +
              |(∫ s in (c.b : ℝ)..((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ), f s) - qRest| :=
              abs_add_le _ _
          _ ≤ ((c.b : ℝ) - (c.a : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) +
              (((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ) - (c.b : ℝ)) *
                ((8 / (2 : ℝ) ^ 64) * 200000) := add_le_add herrCell hrestErr
          _ = (((evalRatBatchLoop rest c.b (acc.add (evalFullCellRun c).1)).2.1 : ℝ) - (c.a : ℝ)) *
                ((8 / (2 : ℝ) ^ 64) * 200000) := by ring
    · rw [if_neg hcond] at hok; exact absurd hok Bool.false_ne_true

theorem encloses_ratBatch_integral {a0 bEnd : ℚ} {cells : List FullCellData} {outB : BInt}
    (ha0_nn : (0 : ℝ) ≤ (a0 : ℝ)) (ha0_pi : (a0 : ℝ) ≤ Real.pi)
    (hok : verifyRatBatch a0 bEnd cells outB = true) :
    outB.Encloses (∫ s in (a0 : ℝ)..(bEnd : ℝ),
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s) := by
  unfold verifyRatBatch at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hle, hloopOk⟩, hendEq⟩, hpadOk⟩ := hok
  obtain ⟨qSum, hqEnc, _, _, herr⟩ :=
    ratBatch_loop_sound cells a0 zero 0 ha0_nn ha0_pi encloses_zero hloopOk
  rw [zero_add] at hqEnc
  rw [hendEq] at herr
  have hE : ((bEnd : ℝ) - (a0 : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) ≤
      (ratBatchPadUnits a0 bEnd : ℝ) / (BScale : ℝ) := by
    unfold ratBatchPadUnits gauss32ErrPerUnitLen
    set len : ℚ := bEnd - a0
    have hlen_nn : 0 ≤ len := sub_nonneg.mpr hle
    have hnum_nn : 0 ≤ len.num := Rat.num_nonneg.mpr hlen_nn
    have hden_pos : (0 : ℝ) < (len.den : ℝ) := by exact_mod_cast len.pos
    have hlen_eq : (bEnd : ℝ) - (a0 : ℝ) = (len.num.toNat : ℝ) / (len.den : ℝ) := by
      have h1 : (bEnd : ℝ) - (a0 : ℝ) = (len : ℝ) := by dsimp [len]; push_cast; rfl
      rw [h1, Rat.cast_def]
      congr 1
      have h2 : (len.num.toNat : ℤ) = len.num := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast h2.symm
    have hS : (BScale : ℝ) = (2 : ℝ) ^ 80 := by unfold BScale; norm_num
    have hconst : ((8 / (2 : ℝ) ^ 64) * 200000) * (BScale : ℝ) = (104857600000 : ℝ) := by
      rw [hS]; norm_num
    rw [le_div_iff₀ (by unfold BScale; positivity), mul_assoc, hconst, hlen_eq]
    have hdiv : ((len.num.toNat * 104857600000 : ℕ) : ℝ) / (len.den : ℝ) ≤
        (((len.num.toNat * 104857600000) / len.den + 1 : ℕ) : ℝ) := by
      have hnat : len.num.toNat * 104857600000 <
          ((len.num.toNat * 104857600000) / len.den + 1) * len.den := by
        have hmod := Nat.div_add_mod (len.num.toNat * 104857600000) len.den
        have hlt := Nat.mod_lt (len.num.toNat * 104857600000) len.pos
        nlinarith
      rw [div_le_iff₀ hden_pos]
      exact_mod_cast hnat.le
    calc (len.num.toNat : ℝ) / (len.den : ℝ) * 104857600000
        = ((len.num.toNat * 104857600000 : ℕ) : ℝ) / (len.den : ℝ) := by push_cast; ring
      _ ≤ (((len.num.toNat * 104857600000) / len.den + 1 : ℕ) : ℝ) := hdiv
  exact encloses_of_padCheck hqEnc herr hE hpadOk

/-- Single-cell specialization of `encloses_ratBatch_integral` so each cell gets its own
`decide +kernel` proof (freeing Lean's kernel WHNF cache after every cell to keep peak RAM < 1.5 GB!). -/
def verifyRatCell (c : FullCellData) (outB : BInt) : Bool :=
  let (gVal, ok) := evalFullCellRun c
  decide (c.a ≤ c.b) &&
  ok &&
  padCheck gVal outB (ratBatchPadUnits c.a c.b)

theorem encloses_ratCell_integral {c : FullCellData} {outB : BInt}
    (hok : verifyRatCell c outB = true) :
    outB.Encloses (∫ s in (c.a : ℝ)..(c.b : ℝ),
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s) := by
  unfold verifyRatCell at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hle, hcellOk⟩, hpadOk⟩ := hok
  have hcellOk' := hcellOk
  unfold evalFullCellRun at hcellOk'
  dsimp only at hcellOk'
  simp only [Bool.and_eq_true] at hcellOk'
  obtain ⟨⟨⟨hadm, hmChk⟩, hhChk⟩, hgOk⟩ := hcellOk'
  have hAdm := admissibleFullCell_of_ratCheck hadm
  set m : ℝ := (((c.a + c.b) / 2 : ℚ) : ℝ)
  set h : ℝ := (((c.b - c.a) / 2 : ℚ) : ℝ)
  have hma : m - h = (c.a : ℝ) := by dsimp [m, h]; push_cast; ring
  have hmb : m + h = (c.b : ℝ) := by dsimp [m, h]; push_cast; ring
  have h2h : 2 * h = (c.b : ℝ) - (c.a : ℝ) := by linarith
  have hNodes : ∀ i : Fin 32, m + h * (2 * gauss32Node i - 1) ∈ Ioo (0 : ℝ) Real.pi := by
    intro i
    have hi := gauss32Node_interior i
    have h1 : m - h < m + h * (2 * gauss32Node i - 1) := by nlinarith [hi.1, hAdm.1]
    have h2 : m + h * (2 * gauss32Node i - 1) < m + h := by nlinarith [hi.2, hAdm.1]
    exact ⟨lt_of_lt_of_le (by positivity) (hAdm.2.1.trans h1.le), lt_of_lt_of_le h2 hAdm.2.2.1⟩
  have hgEnc := encloses_evalGauss32Run (encloses_of_ratCheck hmChk) (encloses_of_ratCheck hhChk)
    (if c.smallS then
      fun i sB =>
        evalFullTraceSmallSRun targetB_dB targetB_tB targetB_pB sB
          (c.logArgReds.getD i.val zero) (c.logSReds.getD i.val zero)
          (c.logNReds.getD i.val zero) (c.logDmReds.getD i.val zero)
          (c.logDpReds.getD i.val zero)
          (c.kArgs.getD i.val 0) (c.kSs.getD i.val 0)
          (c.kNs.getD i.val 0) (c.kDms.getD i.val 0) (c.kDps.getD i.val 0)
    else
      fun i sB =>
        evalFullTraceScaledRun targetB_dB targetB_tB targetB_pB sB
          (c.logArgReds.getD i.val zero) (c.logNReds.getD i.val zero)
          (c.logDmReds.getD i.val zero) (c.logDpReds.getD i.val zero)
          (c.kArgs.getD i.val 0) (c.kNs.getD i.val 0)
          (c.kDms.getD i.val 0) (c.kDps.getD i.val 0))
    (realFullTrace targetB_d (initialNewtonProfile targetB_d) (deriv initialNewtonProfile targetB_d))
    (fun i sB hsB hokI => by
      by_cases hs : c.smallS = true
      · rw [if_pos hs] at hokI ⊢
        exact encloses_evalFullTraceSmallSRun targetB_dB_encloses targetB_tB_encloses
          targetB_pB_encloses hsB (hNodes i) hokI
      · rw [if_neg hs] at hokI ⊢
        exact encloses_evalFullTraceScaledRun targetB_dB_encloses targetB_tB_encloses
          targetB_pB_encloses hsB (hNodes i) hokI)
    hgOk
  set qCell : ℝ := (2 * h) * (∑ i : Fin 32, gauss32Weight i *
    realFullTrace targetB_d (initialNewtonProfile targetB_d)
      (deriv initialNewtonProfile targetB_d) (m + h * (2 * gauss32Node i - 1)))
  have herr : |(∫ s in (c.a : ℝ)..(c.b : ℝ),
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s) - qCell| ≤
      ((c.b : ℝ) - (c.a : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) := by
    have h0 := realFullTrace_gauss32_error_cell targetB_d_mem_Icc hAdm
    dsimp only at h0
    rw [hma, hmb] at h0
    simpa [qCell, h2h] using h0
  have hE : ((c.b : ℝ) - (c.a : ℝ)) * ((8 / (2 : ℝ) ^ 64) * 200000) ≤
      (ratBatchPadUnits c.a c.b : ℝ) / (BScale : ℝ) := by
    unfold ratBatchPadUnits gauss32ErrPerUnitLen
    set len : ℚ := c.b - c.a
    have hlen_nn : 0 ≤ len := sub_nonneg.mpr hle
    have hnum_nn : 0 ≤ len.num := Rat.num_nonneg.mpr hlen_nn
    have hden_pos : (0 : ℝ) < (len.den : ℝ) := by exact_mod_cast len.pos
    have hlen_eq : (c.b : ℝ) - (c.a : ℝ) = (len.num.toNat : ℝ) / (len.den : ℝ) := by
      have h1 : (c.b : ℝ) - (c.a : ℝ) = (len : ℝ) := by dsimp [len]; push_cast; rfl
      rw [h1, Rat.cast_def]
      congr 1
      have h2 : (len.num.toNat : ℤ) = len.num := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast h2.symm
    have hS : (BScale : ℝ) = (2 : ℝ) ^ 80 := by unfold BScale; norm_num
    have hconst : ((8 / (2 : ℝ) ^ 64) * 200000) * (BScale : ℝ) = (104857600000 : ℝ) := by
      rw [hS]; norm_num
    rw [le_div_iff₀ (by unfold BScale; positivity), mul_assoc, hconst, hlen_eq]
    have hdiv : ((len.num.toNat * 104857600000 : ℕ) : ℝ) / (len.den : ℝ) ≤
        (((len.num.toNat * 104857600000) / len.den + 1 : ℕ) : ℝ) := by
      have hnat : len.num.toNat * 104857600000 <
          ((len.num.toNat * 104857600000) / len.den + 1) * len.den := by
        have hmod := Nat.div_add_mod (len.num.toNat * 104857600000) len.den
        have hlt := Nat.mod_lt (len.num.toNat * 104857600000) len.pos
        nlinarith
      rw [div_le_iff₀ hden_pos]
      exact_mod_cast hnat.le
    calc (len.num.toNat : ℝ) / (len.den : ℝ) * 104857600000
        = ((len.num.toNat * 104857600000 : ℕ) : ℝ) / (len.den : ℝ) := by push_cast; ring
      _ ≤ (((len.num.toNat * 104857600000) / len.den + 1 : ℕ) : ℝ) := hdiv
  exact encloses_of_padCheck hgEnc herr hE hpadOk

/-- Combine two adjacent `realFullTrace` integral enclosures cleanly. -/
theorem encloses_adjacent_fullTrace {a b c : ℝ} {I1 I2 : BInt}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ Real.pi)
    (h1 : I1.Encloses (∫ s in a..b,
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s))
    (h2 : I2.Encloses (∫ s in b..c,
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s))
    (hsafe : addSafeB I1 I2 = true) :
    (I1.add I2).Encloses (∫ s in a..c,
      realFullTrace targetB_d (initialNewtonProfile targetB_d)
        (deriv initialNewtonProfile targetB_d) s) := by
  have hint1 := realFullTrace_intervalIntegrable_sub
    (t := initialNewtonProfile targetB_d) (p := deriv initialNewtonProfile targetB_d)
    targetB_d_mem_Ioo ha hab (hbc.trans hc)
  have hint2 := realFullTrace_intervalIntegrable_sub
    (t := initialNewtonProfile targetB_d) (p := deriv initialNewtonProfile targetB_d)
    targetB_d_mem_Ioo (ha.trans hab) hbc hc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  exact encloses_add_of_true h1 h2 hsafe

/-- Subinterval containment for tightening/widening a `BInt` enclosure. -/
def subsetCheck (inner outer : BInt) : Bool :=
  decide (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi)

theorem encloses_of_subsetCheck {inner outer : BInt} {x : ℝ}
    (h : inner.Encloses x) (hsub : subsetCheck inner outer = true) :
    outer.Encloses x := by
  unfold subsetCheck at hsub
  simp only [decide_eq_true_eq] at hsub
  have hS : (0 : ℝ) < (BScale : ℝ) := by unfold BScale; positivity
  have h1 : toReal outer.lo ≤ toReal inner.lo := by
    unfold toReal; apply div_le_div_of_nonneg_right _ hS.le
    have : (outer.lo : ℝ) ≤ (inner.lo : ℝ) := by exact_mod_cast hsub.1
    linarith
  have h2 : toReal inner.hi ≤ toReal outer.hi := by
    unfold toReal; apply div_le_div_of_nonneg_right _ hS.le
    have : (inner.hi : ℝ) ≤ (outer.hi : ℝ) := by exact_mod_cast hsub.2
    linarith
  exact ⟨h1.trans h.1, h.2.trans h2⟩

#print axioms targetB_dB_encloses
#print axioms targetB_tB_encloses
#print axioms targetB_pB_encloses
#print axioms admissibleFullCell_of_ratCheck
#print axioms encloses_ratBatch_integral
#print axioms encloses_ratCell_integral
#print axioms encloses_adjacent_fullTrace

end BInt
end VortexM2
