import VortexM2.PackedRowKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VortexM2.Packed

private def digits (k : Nat) : Terms → Nat
  | [] => 0
  | (a, x) :: rest => a * lane x k + digits k rest

private def small (xs : Terms) : Prop :=
  ∀ t ∈ xs, t.1 < radix ∧ ∀ k, lane t.2 k < radix

private def strip (xs : Terms) : Terms := xs.map fun t => (t.1, t.2 / base)

private theorem lane_succ (x k : Nat) : lane x (k+1) = lane (x / base) k := by
  unfold lane
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem words_small {x n : Nat} (h : wordsOK x n = true) :
    ∀ k, lane x k < radix := by
  induction n generalizing x with
  | zero =>
    simp [wordsOK] at h
    subst x
    simp [lane, radix]
  | succ n ih =>
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rintro (_|k)
    · simpa [lane] using h.1
    · rw [lane_succ]
      exact ih h.2 k

private theorem digits_le {xs : Terms} (h : small xs) (k : Nat) :
    digits k xs ≤ xs.length * (radix * radix) := by
  induction xs with
  | nil => simp [digits]
  | cons t xs ih =>
    rcases t with ⟨a,x⟩
    obtain ⟨ha,hx⟩ := h (a,x) (by simp)
    have hprod : a * lane x k ≤ radix * radix := Nat.mul_le_mul ha.le (hx k).le
    have htail : small xs := fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [digits, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add hprod (ih htail)).trans_eq (Nat.add_comm _ _)

private theorem split_dot (xs : Terms) :
    dot xs = digits 0 xs + base * dot (strip xs) := by
  induction xs with
  | nil => simp [dot, strip, digits]
  | cons t xs ih =>
    rcases t with ⟨a,x⟩
    have he : a*x = a*(x%base) + base*(a*(x/base)) := by
      calc
        a*x = a*(x % base + base * (x / base)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    simp only [dot, strip, List.map_cons, digits, lane, pow_zero, Nat.div_one] at *
    rw [he, ih]
    ring

private theorem digits_strip (xs : Terms) (k : Nat) :
    digits k (strip xs) = digits (k+1) xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rcases t with ⟨a,x⟩
    simp only [strip, List.map_cons, digits, lane_succ] at *
    rw [ih]

private theorem lane_dot {xs : Terms} (hn : xs.length ≤ 128) (h : small xs) (k : Nat) :
    lane (dot xs) k = digits k xs := by
  induction k generalizing xs with
  | zero =>
    have ht : digits 0 xs < base :=
      (digits_le h 0).trans_lt ((Nat.mul_le_mul_right _ hn).trans_lt (by decide +kernel))
    rw [split_dot]
    simp [lane, Nat.mod_eq_of_lt ht]
  | succ k ih =>
    have ht : digits 0 xs < base :=
      (digits_le h 0).trans_lt ((Nat.mul_le_mul_right _ hn).trans_lt (by decide +kernel))
    have hs : small (strip xs) := by
      intro t ht'
      rcases List.mem_map.mp ht' with ⟨u, hu, rfl⟩
      exact ⟨(h u hu).1, fun j => (lane_succ u.2 j) ▸ (h u hu).2 (j+1)⟩
    rw [lane_succ, split_dot, Nat.add_mul_div_left _ _ (by decide : 0 < base),
      Nat.div_eq_of_lt ht, Nat.zero_add, ih (by simpa [strip] using hn) hs, digits_strip]

private def ones (xs : Terms) : Terms := xs.map (fun t => (1, t.2))

private theorem ones_dot (xs : Terms) : dot (ones xs) = rightSum xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rcases t with ⟨a,x⟩
    simp only [ones, List.map_cons, dot, rightSum, one_mul] at *
    exact congrArg (x + ·) ih

private theorem signed_identity (xs : Terms) (k : Nat) :
    Int.ofNat (digits k xs + xs.length * bias * bias) -
    Int.ofNat (bias * (leftSum xs + digits k (ones xs))) = slow k xs := by
  induction xs with
  | nil => simp [digits, leftSum, ones, slow]
  | cons t xs ih =>
    rcases t with ⟨a,x⟩
    simp only [slow, digits, leftSum, ones, List.map_cons, List.length_cons,
      Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at *
    rw [← ih]
    ring

/-- Exact signed dot product, with no carries between columns. The guard is executable.
The result applies also to padded columns, whose biased input is interpreted literally. -/
theorem fast_eq_slow {xs : Terms} {width : Nat} (ok : valid xs width = true) (k : Nat) :
    fast xs k = slow k xs := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have hs : small xs := by
    intro t ht
    exact ⟨(ok.2 t ht).1, words_small (ok.2 t ht).2⟩
  have hs' : small (ones xs) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨u,hu,rfl⟩
    exact ⟨show 1 < radix by decide, (hs u hu).2⟩
  have hn : (ones xs).length ≤ 128 := by simpa [ones] using ok.1
  unfold fast decode
  rw [lane_dot ok.1 hs, ← ones_dot, lane_dot hn hs']
  exact signed_identity xs k

#print axioms fast_eq_slow
end VortexM2.Packed
