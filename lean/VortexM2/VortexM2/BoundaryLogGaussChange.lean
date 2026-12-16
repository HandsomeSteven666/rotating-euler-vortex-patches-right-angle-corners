import VortexM2.BoundaryLogEvalDensity
import VortexM2.MomentsRule
import VortexM2.FarQuadSection

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {G : ℝ → ℝ}

theorem weight_change (hh : 0 < h)
    (he : ∀ s ∈ Icc a (a+h), |F s-G s| ≤ e) :
    |Moments.value F a h-Moments.value G a h| ≤ h*e := by
  have hb (i : Fin 32) : Moments.arg a h (1+gauss32Node i) ∈ Icc a (a+h) := by
    have hi := FarQuad.node i
    unfold Moments.arg
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hi.1 hh.le,
      mul_le_mul_of_nonneg_left hi.2 hh.le]
  rw [Moments.value,Moments.value,← mul_sub,abs_mul,abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  rw [FarQuad.rule,FarQuad.rule,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 32, gauss32Weight i * e := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (gauss32Weight_nonnegative _)]
      exact mul_le_mul_of_nonneg_left (he _ (hb i)) (gauss32Weight_nonnegative _)
    _ = e := by rw [← Finset.sum_mul,gauss32Weight_mass,one_mul]

structure Grid (a b : ℝ) where
  count : ℕ
  edge : ℕ → ℝ
  start : edge 0 = a
  stop : edge count = b
  order : Monotone edge

def Grid.width (q : Grid a b) (i : ℕ) := q.edge (i+1)-q.edge i
def Grid.eval (q : Grid a b) (G : ℝ → ℝ) :=
  ∑ i ∈ Finset.range q.count, Moments.value G (q.edge i) (q.width i)

theorem Grid.length (q : Grid a b) : ∑ i ∈ Finset.range q.count, q.width i = b-a := by
  unfold Grid.width
  rw [Finset.sum_range_sub,q.start,q.stop]

theorem Grid.left (q : Grid a b) (i : ℕ) : a ≤ q.edge i :=
  q.start.symm.trans_le (q.order (Nat.zero_le _))

theorem Grid.right (q : Grid a b) (hi : j < q.count) : q.edge (j+1) ≤ b :=
  (q.order (show j+1 ≤ q.count from hi)).trans_eq q.stop

theorem Grid.step (q : Grid a b) (i : ℕ) : 0 ≤ q.width i :=
  sub_nonneg.mpr (q.order (Nat.le_succ _))

theorem Grid.last (q : Grid a b) (i : ℕ) : q.edge i + q.width i = q.edge (i+1) :=
  add_sub_cancel _ _

end
end VortexM2.BoundaryLog
