import VortexM2.PackedM2
import VortexM2.FiniteCertSums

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

open FiniteCert

private theorem zipDot_eq (a b : List Int) (v : Int) :
    zipDot a b v = v + (a.zipWith (· * ·) b).sum := by
  induction a generalizing b v with
  | nil => simp [zipDot]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipDot]
    | cons y ys => rw [zipDot, ih, List.zipWith_cons_cons, List.sum_cons, add_assoc]

private theorem zipDebt_eq (a b : List Int) (v : Int) :
    zipDebt a b v = v + (a.zipWith (fun x y => absZ x * y) b).sum := by
  induction a generalizing b v with
  | nil => simp [zipDebt]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipDebt]
    | cons y ys =>
      rw [zipDebt, ih, List.zipWith_cons_cons, List.sum_cons, add_assoc]
      rfl

private theorem listNorm_eq (a : List Int) (v : Int) :
    listNorm a v = v + rowNorm a := by
  unfold rowNorm
  induction a generalizing v with
  | nil => simp [listNorm]
  | cons x xs ih =>
    rw [listNorm, ih, List.map_cons, List.sum_cons, add_assoc]
    rfl

private theorem listMid_eq (d : Data) (i k n : Nat) (v : Int) :
    listMidDefect i (row d i) ((List.range' k n).map (fun j => d.cols.getD j #[])) k v =
      v + ((List.range' k n).map (fun j => absZ (diag i j - exactDot d i j))).sum := by
  induction n generalizing k v with
  | zero => simp [listMidDefect]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, listMidDefect, ih, zipDot_eq,
      zero_add, List.sum_cons, add_assoc]
    rfl

theorem fastRowDefect_eq (i : Nat) :
    fastRowDefect i = defect24 M2.d i (exactDot M2.d i) := by
  have hc : densityQCol.size = 128 := M2.checked.dim.2.1
  have ht := listMid_eq M2.d i 0 128 0
  rw [← List.range_eq_range', zero_add] at ht
  change listMidDefect i (row M2.d i) densityQCol.toList 0 0 +
    zipDebt (row M2.d i) densityQRowRadii.toList 0 = _
  rw [asRange _ #[] hc, zipDebt_eq, zero_add]
  exact congrArg (· + debt (row M2.d i) M2.d.radii) ht

theorem fastRowNorm_eq (i : Nat) :
    fastRowNorm i = rowNorm (row M2.d i) := by
  rw [fastRowNorm, listNorm_eq, zero_add]
  rfl

theorem m2_all128_rowDefects_bool :
    allRowDefectsLtAux 3772000000000000000000 128 = true := by
  suffices ∀ n ≤ 128, allRowDefectsLtAux 3772000000000000000000 n = true from this 128 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allRowDefectsLtAux, Bool.and_eq_true, decide_eq_true_eq, fastRowDefect_eq]
    exact ⟨(M2.checked.bounds (show n < 128 from hn)).defect, ih (Nat.le_of_succ_le hn)⟩

theorem m2_all128_rowNorms_bool :
    allRowNormsLeAux 20998511000000 128 = true := by
  suffices ∀ n ≤ 128, allRowNormsLeAux 20998511000000 n = true from this 128 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allRowNormsLeAux, Bool.and_eq_true, decide_eq_true_eq, fastRowNorm_eq]
    exact ⟨(M2.checked.bounds (show n < 128 from hn)).norm, ih (Nat.le_of_succ_le hn)⟩

theorem m2_all128_rowDefects_lt (i : Fin 128) :
    fastRowDefect i.1 < 3772000000000000000000 :=
  allRowDefectsLtAux_sound m2_all128_rowDefects_bool i.1 i.2

theorem m2_all128_rowNorms_le (i : Fin 128) :
    fastRowNorm i.1 ≤ 20998511000000 :=
  allRowNormsLeAux_sound m2_all128_rowNorms_bool i.1 i.2

#print axioms m2_all128_rowDefects_lt
#print axioms m2_all128_rowNorms_le
end VortexM2
