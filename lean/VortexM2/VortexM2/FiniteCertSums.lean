import VortexM2.PackedCertSound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! Expand the integer checker into indexed row sums, without using a default
value to hide a missing row, column, weight, radius or density error. -/
namespace VortexM2.FiniteCert

def rZ (d : Data) (i j : Nat) : Int := (d.rows.getD i #[]).getD j 0
def qZ (d : Data) (j k : Nat) : Int := (d.cols.getD k #[]).getD j 0
def cZ (d : Data) (i k : Nat) : Int := exactDot d i k - rZ d i k * 1000000000000
def diag (i k : Nat) : Int := if k = i then 1000000000000000000000000 else 0

theorem asRange {α : Type} (a : Array α) (x : α) {n : Nat} (h : a.size = n) :
    a.toList = (List.range n).map (fun j => a.getD j x) := by
  subst n
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < a.size := by simpa using hi
    simp [Array.getD, hi']

theorem sumMap (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

variable {d : Data} {b : Caps} {qs : List Nat}

theorem Checked.row_map (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    row d i = (List.range 128).map (rZ d i) :=
  asRange _ 0 (by simpa [row] using (h.lengths hi).1)

theorem Checked.col_map (h : Checked d b qs) {k : Nat} (hk : k < 128) :
    col d k = (List.range 128).map (fun j => qZ d j k) :=
  asRange _ 0 (by simpa [col] using (h.lengths hk).2)

theorem Checked.dot_sum (h : Checked d b qs) {i k : Nat} (hi : i < 128) (hk : k < 128) :
    exactDot d i k = ∑ j ∈ Finset.range 128, rZ d i j * qZ d j k := by
  rw [exactDot, h.row_map hi, h.col_map hk, List.zipWith_map, List.zipWith_self, sumMap]

theorem Checked.debt_sum (h : Checked d b qs) {i : Nat} (hi : i < 128)
    {a : Array Int} (ha : a.size = 128) :
    debt (row d i) a = ∑ j ∈ Finset.range 128, absZ (rZ d i j) * a.getD j 0 := by
  rw [debt, h.row_map hi, asRange a 0 ha, List.zipWith_map, List.zipWith_self, sumMap]

theorem Checked.norm_sum (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    rowNorm (row d i) = ∑ j ∈ Finset.range 128, absZ (rZ d i j) := by
  rw [rowNorm, h.row_map hi, List.map_map, sumMap]
  rfl

theorem Checked.rc_map (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    rc (row d i) (exactDot d i) = (List.range 128).map (fun k => absZ (cZ d i k)) := by
  rw [rc, h.row_map hi, List.zipWith_map, List.zipWith_self]
  rfl

theorem Checked.dim (h : Checked d b qs) :
    d.rows.size = 128 ∧ d.cols.size = 128 ∧ d.radii.size = 128 ∧ d.delta.size = 128 ∧
    d.weights.size = 128 ∧ d.envelope.size = 128 := of_decide_eq_true h.size

theorem Checked.defect_sum (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    defect24 d i (exactDot d i) =
      (∑ k ∈ Finset.range 128, absZ (diag i k - exactDot d i k)) +
      ∑ j ∈ Finset.range 128, absZ (rZ d i j) * d.radii.getD j 0 := by
  rw [defect24, midDefect, sumMap, h.debt_sum hi h.dim.2.2.1]
  rfl

theorem Checked.mass_sum (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    mass27 d i (exactDot d i) =
      1000 * (∑ k ∈ Finset.range 128, absZ (cZ d i k)) +
      ∑ j ∈ Finset.range 128, absZ (rZ d i j) * d.delta.getD j 0 := by
  rw [mass27, h.rc_map hi, sumMap, h.debt_sum hi h.dim.2.2.2.1]

theorem Checked.moment_sum (h : Checked d b qs) {i : Nat} (hi : i < 128) :
    moment30 d i (exactDot d i) =
      (∑ k ∈ Finset.range 128, absZ (cZ d i k) * d.weights.getD k 0) +
      300 * ∑ j ∈ Finset.range 128, absZ (rZ d i j) * d.delta.getD j 0 := by
  rw [moment30, h.rc_map hi, asRange d.weights 0 h.dim.2.2.2.2.1,
    List.zipWith_map, List.zipWith_self, sumMap, h.debt_sum hi h.dim.2.2.2.1]

#print axioms Checked.dot_sum
#print axioms Checked.defect_sum
#print axioms Checked.moment_sum
end VortexM2.FiniteCert
