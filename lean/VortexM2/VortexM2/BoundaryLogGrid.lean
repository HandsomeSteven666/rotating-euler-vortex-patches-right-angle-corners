import VortexM2.BoundaryLogGaussChange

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

theorem Grid.total (q : Grid a b) (f g : ℕ → ℝ)
    (h : ∀ i < q.count, |f i-g i| ≤ q.width i*e) :
    |(∑ i ∈ Finset.range q.count, f i) - ∑ i ∈ Finset.range q.count, g i| ≤ (b-a)*e := by
  rw [← Finset.sum_sub_distrib,← q.length,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi))

theorem Grid.change (q : Grid a b) (he : a < b → ∀ s ∈ Icc a b, |F s-G s| ≤ e) :
    |q.eval F-q.eval G| ≤ (b-a)*e := by
  unfold Grid.eval
  apply q.total
  intro i hi
  rcases (q.step i).eq_or_lt with h|h
  · rw [← h,Moments.value,Moments.value,zero_mul,zero_mul,zero_mul,sub_self,abs_zero]
  apply weight_change h
  intro s hs
  rw [q.last] at hs
  exact he ((q.left i).trans_lt ((sub_pos.mp h).trans_le (q.right hi))) s
    ⟨(q.left i).trans hs.1,hs.2.trans (q.right hi)⟩

def Grid.LocalBound (q : Grid a b) (F : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ i < q.count, 0 < q.width i →
    |(∫ s in q.edge i..q.edge (i+1), F s) -
      Moments.value F (q.edge i) (q.width i)| ≤ q.width i*e

theorem Grid.integrate (q : Grid a b)
    (hi : ∀ l r, a ≤ l → l ≤ r → r ≤ b → IntervalIntegrable F volume l r)
    (he : q.LocalBound F e) :
    |(∫ s in a..b, F s) - q.eval F| ≤ (b-a)*e := by
  have hh (i : ℕ) (h : i < q.count) := hi _ _ (q.left i) (q.order (Nat.le_succ _)) (q.right h)
  have hx := intervalIntegral.sum_integral_adjacent_intervals
    (f:=F) (a:=q.edge) (n:=q.count) hh
  rw [q.start,q.stop] at hx
  rw [← hx,Grid.eval]
  apply q.total
  intro i h
  rcases (q.step i).eq_or_lt with hv|hv
  · have hc := q.last i
    rw [← hv,add_zero] at hc
    rw [← hv,← hc,Moments.value,zero_mul,zero_mul,intervalIntegral.integral_same,sub_self,abs_zero]
  exact he i h hv

end
end VortexM2.BoundaryLog
