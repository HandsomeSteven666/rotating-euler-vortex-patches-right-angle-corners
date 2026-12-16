import VortexM2.ShelfLocal
import VortexM2.PrismBase
import VortexM2.ExchangeTableSound

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box tick node bottom box pp Frame Enclosed Weigh)
local notation "R" => (prec:ℝ)
variable {S : Box} {i j : ℕ}

open Exchange (Table amount line)
def value (m : ℕ) (F : ℝ → ℝ) (s : ℝ) := s*flux m s (F s)

theorem point (h : Prism.Order m F) (hi : i ∈ Ico 18 128) (hs : s ∈ Ioc (node i) (node (i+1))) :
    value m F s ∈ Icc 0 (node (i+1)*((rate (box m i):ℝ)/scale)) := by
  obtain ⟨hl,hu⟩ := hi
  have hx := Ridge.range_node (j:=i) ⟨by omega,by omega⟩
  have hv := Ridge.range_node (j:=i+1) ⟨by omega,by omega⟩
  have hp : s ∈ Ioc 0 Real.pi := ⟨hx.1.trans hs.1,hs.2.trans hv.2⟩
  obtain ⟨hb,he⟩ := h.covers i ⟨by omega,hu⟩
  obtain ⟨ha,hg⟩ := he s (Ioc_subset_Icc_self hs)
  have hn := Prism.top_n hp (F s)
  have hh := flux_nonneg (m:=m) (h.hf.range _ hp).1 hn
  exact ⟨mul_nonneg hp.1.le hh,mul_le_mul hs.2 (flux_bound ha hg hb hn) hh hv.1.le⟩

def term (m i : ℕ) := tick^2*((item m i:ℝ)/scale)

theorem segment (h : Prism.Order m F) (hi : i ∈ Ico 18 128) :
    Table (fun t l u => value m F t ∈ Icc l u)
      (node i) (node (i+1)) 0 (term m i) := by
  have ht := Ridge.node_mono (Nat.le_succ i)
  let y := node (i+1)*((rate (box m i):ℝ)/scale)
  have hs : Table (fun t l u => value m F t ∈ Icc l u) (node i) (node (i+1))
      (amount 0 0 (node i) (node (i+1))) (amount y 0 (node i) (node (i+1))) :=
    .leaf ht fun _ hx => by simpa only [line,zero_mul,add_zero] using point h hi hx
  have he : amount y 0 (node i) (node (i+1)) = term m i := by
    unfold amount term item y node
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ i) 3)]
    push_cast
    ring
  rw [he,show amount 0 0 (node i) (node (i+1)) = 0 by simp [amount]] at hs
  exact hs

theorem table (h : Prism.Order m F) (hn : n ≤ 110) :
    Table (fun t l u => value m F t ∈ Icc l u)
      (node 18) (node (n+18)) 0 (tick^2*((bill m n:ℝ)/scale)) := by
  induction n with
  | zero =>
    have hh : Table (fun t l u => value m F t ∈ Icc l u) (node 18) (node 18)
        (amount 0 0 (node 18) (node 18)) (amount 0 0 (node 18) (node 18)) :=
      .leaf le_rfl (fun _ hx => (hx.1.not_le hx.2).elim)
    simpa [amount,bill] using hh
  | succ n ih =>
    have hh := Table.join
      ⟨Ridge.node_mono (show 18 ≤ n+18 by omega),Ridge.node_mono (Nat.le_succ _)⟩
      (ih (by omega)) (segment h (i:=n+18) ⟨by omega,by omega⟩)
    rw [show n.succ+18=n+18+1 by omega,bill,Nat.cast_add,add_div,mul_add]
    rw [add_zero] at hh
    exact hh

end
end VortexM2.Shelf
