import VortexM2.MomentSumGroup

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open GlobalQ (smallSeed wideSeed endWidth)

def chain (C : ℕ → ℤ) (B : ℕ → ℕ) (m q n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, block C (B j) (B j) m q

def total (C : ℕ → ℤ) :=
  chain C smallSeed 10 40 61 + chain C wideSeed 80 5 4 + block C (2*scale) endWidth 50 8

theorem chain_cost {B : ℕ → ℕ} {q : ℕ} (hc : Accurate F C)
    (hg : ∀ j < n, Grid (Window.node a j) (Window.node a j/m) m (B j) (B j))
    (hq : q*m = 400) :
    |Moments.chain F a m n - value (chain C B m q n)| ≤ (n:ℝ)*(m*(1/2^53)) := by
  have hm : (1:ℝ) ≤ m := by
    have hn : 1 ≤ m := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
    exact_mod_cast hn
  rw [chain,value_sum,Moments.chain,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he := Finset.sum_le_sum (s:=Finset.range n) fun j hj =>
    group_cost hc (hg j (Finset.mem_range.mp hj))
      (div_le_self (Bridge.pc.le.trans (hg j (Finset.mem_range.mp hj)).start) hm) hq
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using he

theorem total_cost (hc : Accurate F C) :
    |Moments.total F - value (total C)| ≤ 1/2^43 := by
  have h₁ := chain_cost (B:=smallSeed) (a:=Tail.cut) (m:=10) (q:=40) (n:=61) hc
    (fun _ hj => by simpa using GlobalQ.small hj) (by decide)
  have h₂ := chain_cost (B:=wideSeed) (a:=1/8) (m:=80) (q:=5) (n:=4) hc
    (fun _ hj => by simpa using GlobalQ.wide hj) (by decide)
  have h₃ := group_cost (q:=8) hc GlobalQ.last (by linarith only [Real.pi_lt_four]) (by decide)
  rw [Moments.total,total,value_add,value_add,add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (by norm_num))

end
end VortexM2.MomentSum
