import VortexM2.FiniteInversePureData

namespace VortexM2

/-- O(n) list dot product for the 128×128 Woodbury inverse check. -/
def zipDot : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => zipDot xs ys (acc + x * y)
  | _, _, acc => acc

/-- O(n) row radius debt `∑_j |R_{ij}| * rad_j`. -/
def zipDebt : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => zipDebt xs ys (acc + intAbs x * y)
  | _, _, acc => acc

/-- O(n) row ℓ¹ norm `∑_j |R_{ij}|`. -/
def listNorm : List Int → Int → Int
  | x :: xs, acc => listNorm xs (acc + intAbs x)
  | [], acc => acc

/-- O(n²) row midpoint defect `∑_k |δ_{ik} * 10²⁴ - (R Q_mid)_{ik}|`. -/
def listMidDefect (i : Nat) (r : List Int) : List (Array Int) → Nat → Int → Int
  | [], _, acc => acc
  | q :: qs, k, acc =>
    let target : Int := if k = i then 1000000000000000000000000 else 0
    let diff := target - zipDot r q.toList 0
    listMidDefect i r qs (k + 1) (acc + intAbs diff)

/-- Total certified defect of row `i` (scaled by `10²⁴`). -/
def fastRowDefect (i : Nat) : Int :=
  let r := (densityRRow.getD i #[]).toList
  listMidDefect i r densityQCol.toList 0 0 + zipDebt r densityQRowRadii.toList 0

/-- Scaled row norm of row `i` of `R` (scaled by `10¹²`). -/
def fastRowNorm (i : Nat) : Int :=
  listNorm (densityRRow.getD i #[]).toList 0

/-- Boolean check over all `n` rows `0 .. n-1` that `fastRowDefect i < 3772 * 10¹⁸`. -/
def allRowDefectsLtAux (bound : Int) : Nat → Bool
  | 0 => true
  | n + 1 => decide (fastRowDefect n < bound) && allRowDefectsLtAux bound n

/-- Boolean check over all `n` rows `0 .. n-1` that `fastRowNorm i ≤ 20998511 * 10⁶`. -/
def allRowNormsLeAux (bound : Int) : Nat → Bool
  | 0 => true
  | n + 1 => decide (fastRowNorm n ≤ bound) && allRowNormsLeAux bound n

theorem allRowDefectsLtAux_sound {bound : Int} :
    ∀ {n : Nat}, allRowDefectsLtAux bound n = true → ∀ i, i < n → fastRowDefect i < bound
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [allRowDefectsLtAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allRowDefectsLtAux_sound h.2 i hlt
    · exact h.1

theorem allRowNormsLeAux_sound {bound : Int} :
    ∀ {n : Nat}, allRowNormsLeAux bound n = true → ∀ i, i < n → fastRowNorm i ≤ bound
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [allRowNormsLeAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allRowNormsLeAux_sound h.2 i hlt
    · exact h.1

/-- Complete 128×128 row defect verification for `m = 2`:
for ALL `i < 128`, `fastRowDefect i < 3772 * 10¹⁸` (i.e. `‖I - R Q‖_∞ < 3.772 × 10⁻³ < 1`).
Uses `native_decide` strictly for pure `Int` arithmetic (no Mathlib, < 300 MB RAM). -/
theorem m2_all128_rowDefects_bool :
    allRowDefectsLtAux 3772000000000000000000 128 = true := by
  native_decide

/-- Complete 128×128 row norm verification for `m = 2`:
for ALL `i < 128`, `fastRowNorm i ≤ 20998511 * 10⁶` (i.e. `‖R‖_∞ ≤ 20.998511`). -/
theorem m2_all128_rowNorms_bool :
    allRowNormsLeAux 20998511000000 128 = true := by
  native_decide

theorem m2_all128_rowDefects_lt (i : Fin 128) :
    fastRowDefect i.1 < 3772000000000000000000 :=
  allRowDefectsLtAux_sound m2_all128_rowDefects_bool i.1 i.2

theorem m2_all128_rowNorms_le (i : Fin 128) :
    fastRowNorm i.1 ≤ 20998511000000 :=
  allRowNormsLeAux_sound m2_all128_rowNorms_bool i.1 i.2

#print axioms m2_all128_rowDefects_lt
#print axioms m2_all128_rowNorms_le
end VortexM2
