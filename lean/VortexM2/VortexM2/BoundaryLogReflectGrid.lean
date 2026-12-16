import VortexM2.BoundaryLogRise

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def reflectNode (q : Grid (pad d) (d/2)) (i : ℕ) :=
  if i ≤ q.count then q.edge i else d-q.edge (2*q.count-i)

theorem reflect_first (q : Grid (pad d) (d/2)) (hi : j ≤ q.count) :
    reflectNode q j = q.edge j := if_pos hi

theorem reflect_second (q : Grid (pad d) (d/2)) (hi : q.count ≤ j) :
    reflectNode q j = d-q.edge (2*q.count-j) := by
  rcases hi.eq_or_lt with he|he
  · subst j
    rw [reflect_first q le_rfl,show 2*q.count-q.count=q.count by omega,q.stop]
    ring
  exact if_neg (not_le.mpr he)

theorem reflect_mono (q : Grid (pad d) (d/2)) : Monotone (reflectNode q) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < q.count
  · rw [reflect_first q h.le,reflect_first q h]
    exact q.order (Nat.le_succ i)
  rw [reflect_second q (le_of_not_gt h),reflect_second q (by omega)]
  exact sub_le_sub_left (q.order (by omega)) _

def reflected (q : Grid (pad d) (d/2)) : Grid (pad d) (low d) where
  count := 2*q.count
  edge := reflectNode q
  start := (reflect_first q (Nat.zero_le _)).trans q.start
  stop := by rw [reflect_second q (by omega),Nat.sub_self,q.start,low]
  order := reflect_mono q

end
end VortexM2.BoundaryLog
