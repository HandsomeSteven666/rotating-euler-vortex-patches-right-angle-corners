import VortexM2.ArcIdentity

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem take_eq (p : List ℤ) :
    decode (p.take 20) = (decode p).take 20 := by
  suffices ∀ (n : ℕ) (a : List ℤ), decode (a.take n) = (decode a).take n from this 20 p
  intro n
  induction n with
  | zero => intro a; simp [decode]
  | succ n ih =>
    intro a
    cases a with
    | nil => rfl
    | cons b bs =>
      change ((b:ℚ)/10^28)::decode (bs.take n) = ((b:ℚ)/10^28)::(decode bs).take n
      rw [ih]

theorem tail_value (h : tailTest p = true) (hz : z ∈ Icc 0 1) :
    |(1-z*centerPolynomial (decode p) z) - Wall.P (factor (p.take 20)) z| ≤ 1/10000 := by
  rw [tailTest,decide_eq_true_eq] at h
  have ht := (weighted_abs_tail ((decode p).drop 20) ((decode p).take 20).length hz.1 hz.2).trans
    (Rat.cast_le (K := ℝ) |>.mpr h.2.1)
  have he (a : List ℚ) :
      QPoly.eval (QPoly.weightedCheb 0 a) z = centerPolynomial a z := by
    rw [QPoly.eval_weightedCheb]
    simp [centerPolynomial]
  have ha := weighted_append ((decode p).take 20) ((decode p).drop 20) 0 z
  rw [List.take_append_drop,he,he,zero_add] at ha
  rw [factor_eq,take_eq,ha]
  rw [show ∀ a b : ℝ, 1-z*(a+b)-(1-z*a) = -(z*b) from by intros; ring,
    abs_neg,abs_mul,abs_of_nonneg hz.1]
  push_cast at ht
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans ht

theorem tail_deriv (h : tailTest p = true) (hz : z ∈ Ioo 0 1) :
    |monoExpr (decode p) z - Wall.P (Wall.slopePoly (factor (p.take 20))) z| ≤ 26/1000 := by
  rw [tailTest,decide_eq_true_eq] at h
  have hlen : (decode p).length = 20+44 := by simp [decode,h.1]
  have htake : ((decode p).take 20).length = 20 := by simp [hlen]
  have hc : (Finset.range 20).sum (fun n => (((decode p).take 20).getD n 0:ℝ)*monoTerm n z) =
      (Finset.range 20).sum (fun n => ((decode p).getD n 0:ℝ)*monoTerm n z) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh := Finset.mem_range.mp hn
    rw [List.getD_eq_getElem _ _ (show n < ((decode p).take 20).length by omega),
      List.getD_eq_getElem _ _ (show n < (decode p).length by omega),List.getElem_take]
  have ht : (Finset.range 44).sum (fun n => (major p n:ℝ)) ≤ 26/1000 := by
    have he : (((List.range 44).map (major p)).sum:ℝ) ≤ 26/1000 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.2.2
    simp only [Rat.cast_list_sum,List.map_map,Function.comp_apply] at he
    rw [← List.sum_toFinset _ List.nodup_range,
      show (List.range 44).toFinset = Finset.range 44 by ext i; simp] at he
    exact he
  rw [slope_eq,take_eq,monoExpr,monoExpr,hlen,htake,Finset.sum_range_add,hc]
  rw [show ∀ a b : ℝ, 1-(a+b)-(1-a) = -b from by intros; ring,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro n _
  unfold major
  push_cast
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using monoTerm_bound (20+n) hz.1 hz.2) (abs_nonneg _)

end
end VortexM2.Arc
