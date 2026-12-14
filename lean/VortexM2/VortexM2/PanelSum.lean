import VortexM2.PanelChord

open Set MeasureTheory
namespace VortexM2.Panels
open Sector Barrier
noncomputable section
variable {m : ℕ} {M A x y u v : ℝ}
variable {p q : Node} {r a : ℚ} {ps : List Node}
def cut : ℝ := 1/10000

theorem before (m : ℕ) (hx : x < M) (hy : y < M) :
    IntervalIntegrable (P m M) volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  rw [uIcc] at hu
  have h : u < M := hu.2.trans_lt (max_lt hx hy)
  exact ((weight_cont m).continuousAt.mul (dB h (height m M)).continuousAt).continuousWithinAt

theorem head (h : checkNodes m r a p ps = true) :
    vertex r a p = true ∧ checkW m p.x = true := by
  cases ps <;> simp only [checkNodes,Bool.and_eq_true] at h
  · exact h.1
  exact h.1.1

theorem step (hm : 1 ≤ m) (ha : 0 ≤ a) (hA : (a:ℝ) ≤ height m r)
    (hp : vertex r a p = true ∧ checkW m p.x = true)
    (hq : vertex r a q = true ∧ checkW m q.x = true) (h : p.x < q.x) :
    (∫ t in (p.x:ℝ)..q.x, P m r t) ≤ (up (price m p q) : ℝ) := by
  obtain ⟨hx,hu⟩ := vertex_ok _ ha hA hp.1
  obtain ⟨hy,hv⟩ := vertex_ok _ ha hA hq.1
  have hxy : (p.x:ℝ) < q.x := by exact_mod_cast h
  have hc : Continuous (chord m p.x p.c (rise p q)) := (weight_cont m).mul
    (continuous_const.add ((continuous_id'.sub continuous_const).mul continuous_const))
  refine le_trans (intervalIntegral.integral_mono_on hxy.le (before m hx.2 hy.2)
    (hc.intervalIntegrable _ _) ?_) (panel hm h hp.2 hq.2)
  intro t ht
  have hp' := chord_le (le_trans (by exact_mod_cast ha) hA) hx hy hxy hu hv ht
  unfold chord rise
  push_cast
  exact mul_le_mul_of_nonneg_left hp' (Vertical.wpos _ _).le

theorem sum_ok (hm : 1 ≤ m) (ha : 0 ≤ a) (hA : (a:ℝ) ≤ height m r)
    (h : checkNodes m r a p ps = true) :
    (∫ t in (p.x:ℝ)..((r:ℝ)-cut), P m r t) ≤ (bill m p ps:ℝ) := by
  induction ps generalizing p with
  | nil =>
    simp only [checkNodes,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [bill,h.2,cut]
  | cons q qs ih =>
    have hp := head h
    rw [checkNodes,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq := head h.2
    have hx := (vertex_ok _ ha hA hp.1).1.2
    have hy := (vertex_ok _ ha hA hq.1).1.2
    have hz : (r:ℝ)-cut < r := sub_lt_self _ (by norm_num [cut])
    rw [← intervalIntegral.integral_add_adjacent_intervals (before m hx hy) (before m hy hz),
      bill,Rat.cast_add]
    exact add_le_add (step hm ha hA hp hq h.1.2) (ih h.2)

theorem checked (hm : 1 ≤ m) (e : check m r a p ps = true) :
    (∫ t in (0:ℝ)..((r:ℝ)-cut), P m r t) < -(1/200) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨ha,hA⟩ := a_ok hm e.1.1
  have h := sum_ok hm ha hA e.1.2
  rw [e.2.1,Rat.cast_zero] at h
  have hu := (Rat.cast_lt (K := ℝ)).mpr e.2.2
  push_cast at hu
  exact h.trans_lt hu
#print axioms checked

end
end VortexM2.Panels
