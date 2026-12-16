import VortexM2.MomentSumValue

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

theorem weight_cost (hc : Accurate F C) (hs : s ∈ Icc Tail.cut Real.pi)
    (hn : GlobalQ.Close s n) (hh : h ∈ Icc (0:ℝ) s) (he : |h-p| ≤ tol*s)
    (l : Fin 32) :
    |gauss32Weight l * (h*F s) - Fine.weight l * (p*read C n)| ≤
      gauss32Weight l * (1/2^54 + 8192*tol) + 1/2^260 := by
  have hd := step_cost hc hs hn hh he
  have hp : |p*read C n| ≤ 8192 := by
    have ht := (mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)).trans (hc _ hs _ hn).2
    have hb := abs_sub_abs_le_abs_sub (p*read C n) (h*F s)
    rw [abs_sub_comm (p*read C n),abs_mul h,abs_of_nonneg hh.1] at hb
    linarith only [ht,hb,hd,show (1:ℝ)/2^54 + 8192*tol ≤ 1 by norm_num [GlobalQ.tol]]
  have hw := (abs_of_nonneg (gauss32Weight_nonnegative l)).le
  exact (Orbit.product hw hp (Fine.weight_error l) hd).trans
    (add_le_add le_rfl (by norm_num))

def term (C : ℕ → ℤ) (k w m i : ℕ) (l : Fin 32) :=
  Fine.weight l * (step w m * read C (place k w m i l))

def panel (C : ℕ → ℤ) (k w m i : ℕ) :=
  ∑ l : Fin 32, term C k w m i l

theorem panel_cost (hc : Accurate F C) (hg : Grid a h m k w) (ha : h ≤ a)
    (hi : i < m) :
    |Moments.value F (a+i*h) h - panel C k w m i| ≤ 1/2^53 := by
  have he (l : Fin 32) :
      |gauss32Weight l * (h*F (point a h i l)) - term C k w m i l| ≤
        gauss32Weight l * (1/2^54 + 8192*tol) + 1/2^260 := by
    have ht := (GlobalQ.point_range hg hi l).1
    obtain ⟨hs,hn,_⟩ := GlobalQ.place_ok hg hi l
    exact weight_cost hc hs hn ⟨hg.step.le,ha.trans ht⟩
      (step_err hg (Nat.zero_lt_of_lt hi) ht) l
  rw [Moments.value,FarQuad.rule,Finset.mul_sum,panel,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [mul_left_comm h (gauss32Weight _)]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun l _ => he l)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,gauss32Weight_mass,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [GlobalQ.tol]

end
end VortexM2.MomentSum
