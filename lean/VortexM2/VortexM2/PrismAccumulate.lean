import VortexM2.PrismOrigin
import VortexM2.ExchangePartition

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (Table amount line)
open Ridge (tick tick_pos)
variable {Q : ℝ → ℝ → ℝ → Prop} {bill terms : ℕ → ℕ}

theorem positive (i : ℕ) : 0 ≤ point i :=
  mul_nonneg tick_pos.le (Nat.cast_nonneg _)

theorem accumulate (h0 : bill 0 = 0)
    (hs : ∀ n, bill (n+1) = bill n + length (n+2)*terms (n+2))
    (hc : ∀ i ∈ Ico 2 128, ∃ l k, (∀ t ∈ piece i, Q t l k) ∧
      k-z*l ≤ (terms i:ℝ)/unit)
    (hn : n ≤ 126) :
    ∃ a b, Table Q 0 (point (n+2)) a b ∧ b-z*a ≤ tick*((bill n:ℝ)/unit) := by
  induction n with
  | zero =>
    rw [h0,Nat.zero_add,first]
    refine ⟨amount 0 0 0 0,amount 0 0 0 0,
      .leaf le_rfl (fun _ ht => (ht.1.not_le ht.2).elim),?_⟩
    simp [amount]
  | succ n ih =>
    obtain ⟨a,b,ht,he⟩ := ih (by omega)
    obtain ⟨l,k,hk,hb⟩ := hc (n+2) ⟨by omega,by omega⟩
    have hv := step (by omega : 2 ≤ n+2)
    have hh : Table Q (point (n+2)) (point (n+2+1))
        (amount l 0 (point (n+2)) (point (n+2+1)))
        (amount k 0 (point (n+2)) (point (n+2+1))) :=
      .leaf hv (fun t h => by simpa only [line,zero_mul,add_zero] using hk t h)
    rw [show n.succ+2=n+2+1 by omega]
    refine ⟨_,_,Table.join ⟨positive _,hv⟩ ht hh,?_⟩
    have hx := mul_le_mul_of_nonneg_left hb
      (mul_nonneg tick_pos.le (Nat.cast_nonneg (α:=ℝ) (length (n+2))))
    rw [hs,Nat.cast_add,Nat.cast_mul]
    unfold amount
    rw [width_eq (by omega)]
    convert add_le_add he hx using 1 <;> ring

theorem evaluate (h0 : bill 0 = 0)
    (hs : ∀ n, bill (n+1) = bill n + length (n+2)*terms (n+2))
    (hc : ∀ i ∈ Ico 2 128, ∃ l k, (∀ t ∈ piece i, Q t l k) ∧
      k-z*l ≤ (terms i:ℝ)/unit)
    (hb : 100*bill 126 ≤ n*128^3*unit) :
    ∃ a b, Table Q 0 Real.pi a b ∧ b-z*a ≤ Real.pi*n/100 := by
  obtain ⟨a,b,ht,he⟩ := accumulate h0 hs hc (n:=126) le_rfl
  rw [show 126+2=(128:ℕ) by decide,last] at ht
  refine ⟨a,b,ht,he.trans ?_⟩
  have hh : (100:ℝ)*bill 126 ≤ (n:ℝ)*128^3*unit := by exact_mod_cast hb
  have hu := unit_pos
  unfold tick
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

end
end VortexM2.Prism
