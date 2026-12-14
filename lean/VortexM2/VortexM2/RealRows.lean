import VortexM2.FiniteCertSums
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Interpret the checked integers as the actual real row sums, including
the outward radius term, signed cancellation and the localized moment. -/
namespace VortexM2.FiniteCert
noncomputable section
abbrev Idx := Fin 128

def R (d : Data) (i j : Idx) : ℝ := (rZ d i j : ℝ) / 10^12
def Q (d : Data) (j k : Idx) : ℝ := (qZ d j k : ℝ) / 10^12
def C (d : Data) (j k : Idx) : ℝ := Q d j k - if k = j then 1 else 0
def rad (d : Data) (j : Idx) : ℝ := (d.radii.getD j 0 : ℝ) / 10^12
def delta (d : Data) (j : Idx) : ℝ := (d.delta.getD j 0 : ℝ) / 10^15
def weight (d : Data) (j : Idx) : ℝ := (d.weights.getD j 0 : ℝ) / 10^6
def height (d : Data) (k : ℕ) : ℝ := (d.envelope.getD k 0 : ℝ) / 10^6
def RQ (d : Data) (i k : Idx) : ℝ := (exactDot d i k : ℝ) / 10^24
def RC (d : Data) (i k : Idx) : ℝ := (cZ d i k : ℝ) / 10^24

def rowError (d : Data) (i : Idx) : ℝ :=
  (∑ k : Idx, |(if k = i then 1 else 0) - RQ d i k|) + ∑ j : Idx, |R d i j| * rad d j
def rowMass (d : Data) (i : Idx) : ℝ :=
  (∑ k : Idx, |RC d i k|) + ∑ j : Idx, |R d i j| * delta d j
def rowMoment (d : Data) (i : Idx) : ℝ :=
  (∑ k : Idx, |RC d i k| * weight d k) + (3/10) * ∑ j : Idx, |R d i j| * delta d j

variable {d : Data} {b : Caps} {qs : List Nat}

private theorem abs_cast (n : ℤ) : (absZ n : ℝ) = |(n : ℝ)| := by
  unfold absZ
  split
  · next h => rw [Int.cast_neg, abs_of_neg (by exact_mod_cast h)]
  · next h => rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]

private theorem sum_cast (f : ℕ → ℤ) :
    ((∑ i ∈ Finset.range 128, f i : ℤ) : ℝ) = ∑ i : Idx, (f i.val : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range f, Int.cast_sum]

theorem Checked.RQ_eq (h : Checked d b qs) (i k : Idx) :
    RQ d i k = ∑ j : Idx, R d i j * Q d j k := by
  rw [RQ,h.dot_sum i.isLt k.isLt,sum_cast,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R,Q,Int.cast_mul]; ring

theorem RC_eq (d : Data) (i k : Idx) : RC d i k = RQ d i k - R d i k := by
  unfold RC cZ RQ R
  push_cast
  ring

theorem Checked.RC_mul (h : Checked d b qs) (i k : Idx) :
    RC d i k = ∑ j : Idx, R d i j * C d j k := by
  rw [RC_eq,h.RQ_eq]
  simp [C, mul_sub, Finset.sum_sub_distrib]

theorem Checked.error_scaled (h : Checked d b qs) (i : Idx) :
    (defect24 d i (exactDot d i) : ℝ) = 10^24 * rowError d i := by
  rw [h.defect_sum i.isLt, Int.cast_add, sum_cast, sum_cast, rowError,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_cast,Int.cast_sub, ← abs_of_pos (show (0:ℝ) < 10^24 by norm_num), ← abs_mul, RQ]
    apply congrArg abs
    simp only [diag, ← Fin.ext_iff]
    split <;> push_cast <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, abs_cast, R,rad,abs_div,abs_of_pos (show (0:ℝ)<10^12 by norm_num)]
    ring

theorem Checked.mass_scaled (h : Checked d b qs) (i : Idx) :
    (mass27 d i (exactDot d i) : ℝ) = 10^27 * rowMass d i := by
  rw [h.mass_sum i.isLt, Int.cast_add, Int.cast_mul, sum_cast, sum_cast,
    rowMass, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_cast,RC,abs_div,abs_of_pos (show (0:ℝ)<10^24 by norm_num)]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,abs_cast,R,delta,abs_div,abs_of_pos (show (0:ℝ)<10^12 by norm_num)]
    ring

theorem Checked.moment_scaled (h : Checked d b qs) (i : Idx) :
    (moment30 d i (exactDot d i) : ℝ) = 10^30 * rowMoment d i := by
  rw [h.moment_sum i.isLt, Int.cast_add, Int.cast_mul, sum_cast, sum_cast, rowMoment,
    mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, abs_cast, RC, weight, abs_div, abs_of_pos (show (0:ℝ)<10^24 by norm_num)]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,abs_cast,R,delta,abs_div,abs_of_pos (show (0:ℝ)<10^12 by norm_num)]
    push_cast
    ring

theorem cell_scaled (d : Data) (k : ℕ) :
    (cell d k : ℝ) = 10^30 * height d k := by
  unfold cell height
  push_cast
  ring

structure RealBounds (d : Data) (e s z l : ℝ) : Prop where
  err : ∀ i, rowError d i ≤ e
  mass : ∀ i, rowMass d i ≤ s
  mom : ∀ i, rowMoment d i ≤ z
  left : ∀ i : Idx, height d i.val + rowMoment d i ≤ l
  right : ∀ i : Idx, height d (i.val+1) + rowMoment d i ≤ l

theorem Checked.real (h : Checked d b qs) {e s z l : ℝ}
    (he : (b.defect : ℝ) ≤ 10^24*e) (hs : (b.mass : ℝ) ≤ 10^27*s)
    (hz : (b.weighted : ℝ) ≤ 10^30*z) (hl : (b.localCap : ℝ) ≤ 10^30*l) :
    RealBounds d e s z l := by
  constructor <;> intro i
  · have h' := (h.bounds i.isLt).defect.le
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<10^24 by norm_num)
    rw [← h.error_scaled i]
    exact le_trans (by exact_mod_cast h') he
  · have h' := (h.bounds i.isLt).mass
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<10^27 by norm_num)
    rw [← h.mass_scaled i]
    exact le_trans (by exact_mod_cast h') hs
  · have h' := (h.bounds i.isLt).moment
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<10^30 by norm_num)
    rw [← h.moment_scaled i]
    exact le_trans (by exact_mod_cast h') hz
  · have h' := (h.bounds i.isLt).here
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<10^30 by norm_num)
    rw [mul_add,← h.moment_scaled i,← cell_scaled]
    exact le_trans (by exact_mod_cast h') hl
  · have h' := (h.bounds i.isLt).next
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<10^30 by norm_num)
    rw [mul_add,← h.moment_scaled i,← cell_scaled]
    exact le_trans (by exact_mod_cast h') hl

#print axioms Checked.RC_mul
#print axioms Checked.real
end
end VortexM2.FiniteCert
