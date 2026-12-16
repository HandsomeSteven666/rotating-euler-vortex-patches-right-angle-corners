import VortexM2.PrismVerified
import VortexM2.Stage34
import VortexM2.AxisProfiles

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

open Ridge (tick node)

def point (i : ℕ) := tick * (start i:ℝ)
def piece (i : ℕ) := Ioc (point i) (point (i+1))

theorem first : point 2 = 0 := by simp [point,start]
theorem normal (hi : 3 ≤ i) : point i = node i := by
  simp [point,start,show i ≠ 2 by omega,node]
theorem last : point 128 = Real.pi := by rw [normal (by decide),Ridge.node_last]

theorem inc (hi : 2 ≤ i) : start i ≤ start (i+1) := by
  by_cases he : i = 2
  · subst i; decide
  rw [start,start,if_neg he,if_neg (by omega)]
  exact Nat.pow_le_pow_left (Nat.le_succ _) _

theorem step (hi : 2 ≤ i) : point i ≤ point (i+1) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (inc hi)) Ridge.tick_pos.le

theorem width_eq (hi : 2 ≤ i) :
    point (i+1) - point i = tick * (length i:ℝ) := by
  rw [point,point,length,Nat.cast_sub (inc hi),mul_sub]

theorem origin (hs : s ∈ piece 2) (hy : y ∈ Icc 0 (2*s)) (m : ℕ) :
    Enclosed (sample m 2) s y := by
  have h : s ∈ Ioc (0:ℝ) (node 3) := by
    change s ∈ Ioc (point 2) (point 3) at hs
    rwa [first,normal (by decide)] at hs
  have hh : s ≤ 1/18000 := h.2.trans (by norm_num [node,tick];linarith only [Real.pi_lt_four])
  have he : 1-Real.cos s ≤ 2/10^9 := by
    linarith only [one_sub_cos_le_quad s,pow_le_pow_left₀ h.1.le hh 2]
  have hp : 9998/10000 ≤ Real.exp (-y) := by
    linarith only [Real.add_one_le_exp (-y),hy.2,hh]
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1)
  unfold Enclosed
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,Ridge.val_pos _,?_,?_⟩
  all_goals norm_num [sample,Ridge.coord,Ridge.val,prec] <;>
    linarith only [he,hp,hu,hy.1,Real.cos_le_one s]

structure Order (m : ℕ) (F : ℝ → ℝ) : Prop where
  small : m = 2 ∨ m = 3
  covers : Ridge.Covers m F
  hf : Ridge.Data F
  bound : ∀ s ∈ Ioc (0:ℝ) Real.pi, F s ≤ 2*s

theorem two : Order 2 Scalar.old :=
  ⟨Or.inl rfl,Crest.covers2,Ridge.data2,fun _ hs => (Axis.source2 _ hs).span.2⟩

theorem three : Order 3 Solo.F :=
  ⟨Or.inr rfl,Crest.covers3,Ridge.data3,fun _ hs => (Axis.source3 _ hs).span.2⟩

theorem Order.cell (h : Order m F) (hi : i ∈ Ico 2 128) (hs : s ∈ piece i) :
    Enclosed (sample m i) s (F s) := by
  obtain ⟨hl,hu⟩ := hi
  rcases hl.eq_or_lt with he|he
  · subst i
    have hd : s ∈ Ioc 0 Real.pi := by
      change s ∈ Ioc (point 2) (point 3) at hs
      rw [first,normal (by decide)] at hs
      exact ⟨hs.1,hs.2.trans (Ridge.range_node (j:=3) (by decide)).2⟩
    exact origin hs ⟨(h.hf.range _ hd).1,h.bound _ hd⟩ _
  rw [piece,normal he,normal (by omega)] at hs
  rw [sample,if_neg (by omega)]
  exact ((h.covers i ⟨he,hu⟩).2 _ (Ioc_subset_Icc_self hs)).1

end
end VortexM2.Prism
