import VortexM2.PackedM2
import VortexM2.FiniteCertSums

namespace VortexM2

/-- Entry (R * C^mid)_{i,k} in scale 10^24, where C^mid = Q - I. -/
def fastRCMidEntry (i k : Nat) : Int :=
  let row := densityRRow.getD i #[]
  let col := densityQCol.getD k #[]
  dot128 row col - row.getD k 0 * densityInvScale

/-- ∑_j |R_{ij}| * δ_j in scale 10^27. -/
def fastRowDeltaSum27 (i : Nat) : Int :=
  let row := densityRRow.getD i #[]
  let rec go (j : Nat) (acc : Int) : Int :=
    if _h : j < 128 then
      go (j + 1) (acc + intAbs (row.getD j 0) * m2DeltaUpper15.getD j 0)
    else acc
  go 0 0

/-- Row i of lem:woodbury(iii): 1000 * ∑_k |(R C^mid)_{ik}| + ∑_j |R_{ij}| δ_j (scale 10^27). -/
def signedDensitySRow27 (i : Nat) : Int :=
  let rec go (k : Nat) (acc : Int) : Int :=
    if _h : k < 128 then
      go (k + 1) (acc + intAbs (fastRCMidEntry i k))
    else acc
  1000 * go 0 0 + fastRowDeltaSum27 i


/-- Uncorrected moments in units 10⁻³⁰. RC has scale 10²⁴, and the density
error has scale 10²⁷, so the latter is multiplied by 1000 × 0.3. -/
def signedDensityMoment30 (i : Nat) : Int :=
  (List.range 128).foldl (fun acc k =>
      acc + intAbs (fastRCMidEntry i k) * m2HatWeight6 k)
    (300 * fastRowDeltaSum27 i)

def checkAll128SignedDensityS : Bool :=
  (List.range 128).all fun i =>
    decide (signedDensitySRow27 i ≤ 204 * 10^26)

def checkAll128SignedDensityZT : Bool :=
  let moments := ((List.range 128).map signedDensityMoment30).toArray
  checkHatGrid && (List.range 128).all fun k =>
    let zl := if k == 0 then 0 else moments.getD (k-1) 0
    let zr := moments.getD k 0
    decide (zr ≤ 805 * 10^27 ∧
      m2Envelope6.getD k 0 * 10^24 + max zl zr ≤ 8527 * 10^26)

open FiniteCert

private theorem m2_r (i j : Nat) : rZ M2.d i j = (densityRRow.getD i #[]).getD j 0 := by
  unfold rZ
  rw [show M2.d.rows = densityRRow from rfl]

private theorem m2_q (j k : Nat) : qZ M2.d j k = (densityQCol.getD k #[]).getD j 0 := by
  unfold qZ
  rw [show M2.d.cols = densityQCol from rfl]

private theorem dot128_eq_sum (x y : Array Int) (n : Nat) (z : Int) :
    dot128Aux x y n z = z + ∑ j ∈ Finset.range n, x.getD j 0 * y.getD j 0 := by
  induction n generalizing z with
  | zero => simp [dot128Aux]
  | succ n ih =>
    rw [dot128Aux, ih, Finset.sum_range_succ]
    abel

theorem fastRCMidEntry_eq {i k : Nat} (hi : i < 128) (hk : k < 128) :
    fastRCMidEntry i k = cZ M2.d i k := by
  simp only [fastRCMidEntry, dot128, cZ]
  rw [dot128_eq_sum, zero_add, M2.checked.dot_sum hi hk]
  simp only [m2_r, m2_q, densityInvScale]

private theorem loop_eq (f : Nat → Int → Int) (g : Nat → Int)
    (h : ∀ j z, j < 128 → f j z = f (j+1) (z + g j))
    (ht : ∀ z, f 128 z = z) : f 0 0 = ∑ j ∈ Finset.range 128, g j := by
  have aux (n : Nat) (hn : n ≤ 128) : f 0 0 = f n (∑ j ∈ Finset.range n, g j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih (Nat.le_of_succ_le hn), h n _ hn, Finset.sum_range_succ]
  exact (aux 128 le_rfl).trans (ht _)

private theorem delta_eq (i : Nat) :
    fastRowDeltaSum27 i =
      ∑ j ∈ Finset.range 128, absZ (rZ M2.d i j) * M2.d.delta.getD j 0 := by
  unfold fastRowDeltaSum27
  apply loop_eq
  · intro j z hj
    rw [fastRowDeltaSum27.go, dif_pos hj]
    rw [m2_r, show M2.d.delta = m2DeltaUpper15 from rfl]
    simp only [absZ,intAbs]
  · intro z
    rw [fastRowDeltaSum27.go, dif_neg (Nat.lt_irrefl _)]

theorem signedDensitySRow_eq {i : Nat} (hi : i < 128) :
    signedDensitySRow27 i = mass27 M2.d i (exactDot M2.d i) := by
  rw [M2.checked.mass_sum hi, signedDensitySRow27, delta_eq]
  refine congrArg (fun t : Int => 1000*t + _) ?_
  apply loop_eq
  · intro j z hj
    rw [signedDensitySRow27.go, dif_pos hj, fastRCMidEntry_eq hi hj]
    rfl
  · intro z
    rw [signedDensitySRow27.go, dif_neg (Nat.lt_irrefl _)]

set_option maxRecDepth 4096 in
theorem m2_hat_weights_exact :
    M2.hats = ((List.range 128).map m2HatWeight6).toArray := by decide +kernel

private theorem fold_eq_sum (f : Nat → Int) (n : Nat) (z : Int) :
    (List.range n).foldl (fun v i => v + f i) z = z + ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [add_assoc]

theorem signedDensityMoment_eq {i : Nat} (hi : i < 128) :
    signedDensityMoment30 i = moment30 M2.d i (exactDot M2.d i) := by
  rw [M2.checked.moment_sum hi, signedDensityMoment30, delta_eq,
    fold_eq_sum (fun k => intAbs (fastRCMidEntry i k) * m2HatWeight6 k), add_comm]
  apply (add_left_inj _).mpr
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hw : M2.d.weights.getD k 0 = m2HatWeight6 k := by
    change M2.hats.getD k 0 = _
    rw [m2_hat_weights_exact]
    simp [Array.getD, hk']
  rw [fastRCMidEntry_eq hi hk', hw]
  rfl

theorem m2_all128_signedDensityS_cert : checkAll128SignedDensityS = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hl := List.mem_range.mp hi
  apply decide_eq_true
  rw [signedDensitySRow_eq hl]
  exact (M2.checked.bounds hl).mass

private theorem getMoment (k : Nat) (hk : k < 128) :
    ((List.range 128).map signedDensityMoment30).toArray.getD k 0 =
      moment30 M2.d k (exactDot M2.d k) := by
  rw [← signedDensityMoment_eq hk]
  simp [Array.getD, hk]

theorem m2_all128_signedDensityZT_cert : checkAll128SignedDensityZT = true := by
  unfold checkAll128SignedDensityZT
  refine Bool.and_eq_true_iff.mpr ⟨m2_prefix32_grid,List.all_eq_true.mpr ?_⟩
  intro k hk
  have hl := List.mem_range.mp hk
  have hr := M2.checked.bounds hl
  apply decide_eq_true
  dsimp only
  rw [getMoment k hl]
  refine ⟨hr.moment, ?_⟩
  rw [add_max, max_le_iff]
  refine ⟨?_,hr.here⟩
  cases k with
  | zero => decide +kernel
  | succ k =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, if_false, Nat.succ_sub_one]
    rw [getMoment k (by omega)]
    exact (M2.checked.bounds (show k < 128 by omega)).next

#print axioms signedDensityMoment_eq
#print axioms m2_all128_signedDensityS_cert
#print axioms m2_all128_signedDensityZT_cert
end VortexM2
