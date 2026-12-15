import VortexM2.RidgeIntegrate

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem one_cell (hf : Data F) (h : Covers m F) (hd : d ∈ Ioc 0 Real.pi)
    (hD : Enclosed (box m i) d (F d)) (hj : j ∈ Ico 3 128) :
    tick * ((term m i j:ℝ)/(P*U)) ≤ ∫ s in node j..node (j+1), integrand m F d s := by
  obtain ⟨hb,he⟩ := h j hj
  obtain ⟨hl,hu⟩ := hj
  have h1 : 0 ≤ node j := (node_pos (by omega : 0 < j)).le
  have h2 := node_mono (Nat.le_succ j)
  have h3 := (node_mono (show j+1 ≤ 128 from hu)).trans_eq node_last
  have hg : IntervalIntegrable (fun _ : ℝ => (score (box m i) (box m j):ℝ)/(P*U))
      volume (node j) (node (j+1)) := continuous_const.intervalIntegrable _ _
  refine le_trans ?_ (compare (hf.int m (Ioc_subset_Icc_self hd)) h1 h2 h3 hg (d:=d)
    (fun s hs hs' => score_le hD (he s hs).1 hb (he s hs).2 (Ioc_subset_Icc_self hd) hs'))
  rw [intervalIntegral.integral_const,smul_eq_mul,term,Int.cast_mul,Int.ofNat_eq_coe,
    Int.cast_natCast,Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ j) 3)]
  unfold node
  push_cast
  exact le_of_eq (by ring)

theorem sum_cells (hf : Data F) (h : Covers m F) (hd : d ∈ Ioc 0 Real.pi)
    (hD : Enclosed (box m i) d (F d)) (n : ℕ) (hn : n ≤ 125) :
    tick * ((total m i n:ℝ)/(P*U)-64*27) ≤
      ∫ s in (0:ℝ)..node (n+3), integrand m F d s := by
  induction n with
  | zero => simpa only [total,Int.cast_zero,zero_div,zero_sub,Nat.zero_add] using first_row hf m hd
  | succ n ih =>
    have hi := hf.int m (Ioc_subset_Icc_self hd)
    have ha := range_node (j:=n+3) ⟨by omega,by omega⟩
    have hb := range_node (j:=n+3+1) ⟨by omega,by omega⟩
    rw [show n.succ+3=n+3+1 by omega,← intervalIntegral.integral_add_adjacent_intervals
      (part hi le_rfl ha.1.le ha.2) (part hi ha.1.le (node_mono (Nat.le_succ _)) hb.2)]
    refine le_trans ?_ (add_le_add (ih (by omega)) (one_cell hf h hd hD (j:=n+3) ⟨by omega,by omega⟩))
    rw [total,Int.cast_add]
    exact le_of_eq (by ring)

theorem row (hf : Data F) (h : Covers m F) (hd : d ∈ Ioc 0 Real.pi)
    (hD : Enclosed (box m i) d (F d)) :
    tick * ((total m i 125:ℝ)/(P*U)-64*27) ≤ Scalar.total m F d := by
  have h1 := sum_cells hf h hd hD 125 le_rfl
  rw [show 125+3 = (128:ℕ) by decide,node_last,
    intervalIntegral.integral_of_le Real.pi_pos.le] at h1
  exact h1

end
end VortexM2.Ridge
