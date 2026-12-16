import VortexM2.MomentSumWeight

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

variable {q : ℕ}

def den : ℕ := 400*scale^3
def value (z : ℤ) : ℝ := (z:ℝ)/den

def block (C : ℕ → ℤ) (k w m q : ℕ) : ℤ :=
  (q:ℤ)*w * ∑ i ∈ Finset.range m, ∑ l : Fin 32, (Fine.wi l:ℤ) * C (place k w m i l)

theorem value_add (u v : ℤ) : value (u+v) = value u + value v := by
  rw [value,value,value,Int.cast_add,add_div]

theorem value_sum (G : ℕ → ℤ) (n : ℕ) :
    value (∑ i ∈ Finset.range n, G i) = ∑ i ∈ Finset.range n, value (G i) := by
  simp only [value,Int.cast_sum,Finset.sum_div]

theorem block_eq (hq : q*m = 400) (C : ℕ → ℤ) (k w : ℕ) :
    value (block C k w m q) = ∑ i ∈ Finset.range m, panel C k w m i := by
  have hm : (0:ℝ) < m := by
    have hn : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
    exact_mod_cast hn
  have hh : (q:ℝ)*m = 400 := by exact_mod_cast hq
  have hs := scale_pos
  rw [block,value,den]
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div,panel]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [term,read,step,Fine.weight]
  field_simp
  rw [← hh]
  ring

theorem group_cost (hc : Accurate F C) (hg : Grid a h m k w) (ha : h ≤ a)
    (hq : q*m = 400) :
    |Moments.group F a h m - value (block C k w m q)| ≤ (m:ℝ)*(1/2^53) := by
  rw [block_eq hq,Moments.group,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he := Finset.sum_le_sum (s:=Finset.range m) fun _ hi =>
    panel_cost hc hg ha (Finset.mem_range.mp hi)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using he

end
end VortexM2.MomentSum
