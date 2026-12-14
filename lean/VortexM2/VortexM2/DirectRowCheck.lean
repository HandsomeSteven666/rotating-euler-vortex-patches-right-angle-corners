import VortexM2.FiniteCertSums

/-! Common version of the original descending-index check for m = 3,4.
All three comparisons still use the unrounded integer thresholds. -/
namespace VortexM2.FiniteCert

def dotAux (a b : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => dotAux a b n (acc + a.getD n 0 * b.getD n 0)

def directDot (a b : Array Int) : Int := dotAux a b 128 0

def normAux (r : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => normAux r n (acc + absZ (r.getD n 0))

def debtAux (r rad : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => debtAux r rad n (acc + absZ (r.getD n 0) * rad.getD n 0)

def checkAux (d : Data) (i : Nat) (r : Array Int) : Nat → Int → Int → Int × Int
  | 0, a, b => (a,b)
  | k + 1, a, b =>
    let dot := directDot r (d.cols.getD k #[])
    let target : Int := if k == i then 1000000000000000000000000 else 0
    checkAux d i r k (a + absZ (target - dot)) (b + absZ (dot - r.getD k 0 * 1000000000000))

def directCheck (d : Data) (b : Caps) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let r := d.rows.getD n #[]
    let rn := normAux r 128 0
    let rad := debtAux r d.radii 128 0
    let del := debtAux r d.delta 128 0
    let (midDef,rcSum) := checkAux d n r 128 0 0
    if decide (midDef + rad < b.defect) && decide (rn ≤ b.norm) &&
        decide (1000 * rcSum + del ≤ b.mass) then directCheck d b n
    else false

private theorem dot_eq (x y : Array Int) (n : Nat) (a : Int) :
    dotAux x y n a = a + ∑ j ∈ Finset.range n, x.getD j 0 * y.getD j 0 := by
  induction n generalizing a with
  | zero => simp [dotAux]
  | succ n ih => rw [dotAux, ih, Finset.sum_range_succ]; abel

private theorem norm_eq (x : Array Int) (n : Nat) (a : Int) :
    normAux x n a = a + ∑ j ∈ Finset.range n, absZ (x.getD j 0) := by
  induction n generalizing a with
  | zero => simp [normAux]
  | succ n ih => rw [normAux, ih, Finset.sum_range_succ]; abel

private theorem debt_eq (x y : Array Int) (n : Nat) (a : Int) :
    debtAux x y n a = a + ∑ j ∈ Finset.range n, absZ (x.getD j 0) * y.getD j 0 := by
  induction n generalizing a with
  | zero => simp [debtAux]
  | succ n ih => rw [debtAux, ih, Finset.sum_range_succ]; abel

variable {d : Data} {b : Caps} {qs : List Nat}

private theorem check_eq (h : Checked d b qs) {i n : Nat} (hi : i < 128) (hn : n ≤ 128)
    (x y : Int) :
    checkAux d i (d.rows.getD i #[]) n x y =
      (x + ∑ k ∈ Finset.range n, absZ (diag i k - exactDot d i k),
       y + ∑ k ∈ Finset.range n, absZ (cZ d i k)) := by
  induction n generalizing x y with
  | zero => simp [checkAux]
  | succ n ih =>
    have hd : directDot (d.rows.getD i #[]) (d.cols.getD n #[]) = exactDot d i n := by
      rw [directDot, dot_eq, zero_add, h.dot_sum hi hn]
      rfl
    rw [checkAux, ih (Nat.le_of_succ_le hn)]
    simp only [hd, beq_iff_eq, Finset.sum_range_succ, diag, cZ, rZ]
    have flip (a p q : Int) : a + p + q = a + (q+p) := by abel
    exact Prod.ext (flip _ _ _) (flip _ _ _)

theorem Checked.direct (h : Checked d b qs) {n : Nat} (hn : n ≤ 128) :
    directCheck d b n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : n < 128 := hn
    obtain ⟨h₁,h₂,h₃,_⟩ := h.bounds hi
    rw [h.defect_sum hi] at h₁
    rw [h.norm_sum hi] at h₂
    rw [h.mass_sum hi] at h₃
    rw [directCheck, check_eq h hi le_rfl]
    simp only [norm_eq, debt_eq, zero_add, Bool.and_eq_true, decide_eq_true_eq]
    exact (if_pos ⟨⟨h₁,h₂⟩,h₃⟩).trans (ih (Nat.le_of_succ_le hn))

#print axioms Checked.direct
end VortexM2.FiniteCert
