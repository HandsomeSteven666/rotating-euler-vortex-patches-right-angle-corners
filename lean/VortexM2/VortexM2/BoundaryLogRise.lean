import VortexM2.BoundaryLogRamp

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {o : ℝ} {N : ℕ}

def rise (hd : 0 < d) (hn : 0 < n) (ha : min (o+pad d) b = a)
    (hb : b ≤ o + ramp d n (N*n)) : Grid a b where
  count := N*n
  edge i := min (o+ramp d n i) b
  start := by rwa [ramp_zero]
  stop := min_eq_right hb
  order := fun _ _ hij => min_le_min_right _ (add_le_add le_rfl (ramp_mono hd hn hij))

def Grid.Rate (q : Grid a b) (o : ℝ) (n : ℕ) :=
  ∀ i < q.count, 0 < q.width i → (n:ℝ)*q.width i ≤ q.edge i - o

theorem rise_rate (hd : 0 < d) (hn : 0 < n) (ha : min (o+pad d) b = a)
    (hb : b ≤ o + ramp d n (N*n)) :
    (rise hd hn ha hb).Rate o n := by
  intro i _ hi
  change 0 < min (o+ramp d n (i+1)) b - min (o+ramp d n i) b at hi
  have hs : o+ramp d n i ≤ b := by
    by_contra! h
    rw [min_eq_right h.le] at hi
    exact (not_lt.mpr (min_le_right _ _)) (sub_pos.mp hi)
  simp only [Grid.width,rise,min_eq_left hs,add_sub_cancel_left]
  have he : min (o+ramp d n (i+1)) b - (o+ramp d n i) ≤ ramp d n (i+1)-ramp d n i :=
    by linarith only [min_le_left (o+ramp d n (i+1)) b]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (ramp_rate hd hn i)

theorem half_start (hd : 0 < d) : min (0+pad d) (d/2) = pad d := by
  rw [zero_add,min_eq_left (pad_half hd).le]

theorem half_end (hn : 0 < n) (d : ℝ) : d/2 ≤ 0+ramp d n (79*n) := by
  rw [ramp_node hn,pad]
  exact le_of_eq (by ring)

def lowerGrid (hd : 0 < d) (hn : 0 < n) : Grid (pad d) (d/2) :=
  rise hd hn (half_start hd) (half_end hn d)

theorem upper_start (hd : 0 < d) : min (d+pad d) (top d) = high d := by
  rw [top,← min_assoc,min_eq_left (by linarith only [pad_half hd,hd] : d+pad d ≤ 96*d)]
  rfl

theorem upper_end (hd : 0 < d) (hn : 0 < n) : top d ≤ d+ramp d n (87*n) := by
  rw [ramp_node hn,pad]
  exact le_trans (min_le_left _ _) (by linarith only [hd])

def upperGrid (hd : 0 < d) (hn : 0 < n) : Grid (high d) (top d) :=
  rise hd hn (upper_start hd) (upper_end hd hn)

end
end VortexM2.BoundaryLog
