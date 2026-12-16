import VortexM2.BoxesPanel

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

structure Group where
  base : ℕ
  width : ℕ
  count : ℕ
  factor : ℕ

def plan (j : ℕ) : Group :=
  if j < 61 then
    ⟨GlobalQ.smallSeed j, GlobalQ.smallSeed j, 10, 40⟩
  else if j < 65 then
    ⟨GlobalQ.wideSeed (j-61), GlobalQ.wideSeed (j-61), 80, 5⟩
  else ⟨2*Fine.scale, GlobalQ.endWidth, 50, 8⟩

def site (j i : ℕ) : Position :=
  ⟨(plan j).base, (plan j).width, (plan j).count, (plan j).factor, i⟩

def portionSum (C : ℕ → ℤ) (j n : ℕ) :=
  ∑ i ∈ Finset.range n, portion C (site j i)

def groupSum (C : ℕ → ℤ) (j : ℕ) :=
  portionSum C j (plan j).count

theorem group_eq (C : ℕ → ℤ) (j : ℕ) :
    groupSum C j = block C (plan j).base (plan j).width (plan j).count (plan j).factor := by
  rw [groupSum,portionSum,block,Finset.mul_sum]
  rfl

def upto (C : ℕ → ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, groupSum C j
def costs (n : ℕ) := ∑ j ∈ Finset.range n, (plan j).count*8

theorem sum_eq (C : ℕ → ℤ) : upto C 66 = total C := by
  have hs (j : ℕ) (hj : j < 61) :
      groupSum C j = block C (GlobalQ.smallSeed j) (GlobalQ.smallSeed j) 10 40 := by
    rw [group_eq,plan,if_pos hj]
  have hw (j : ℕ) (hj : j < 4) :
      groupSum C (61+j) = block C (GlobalQ.wideSeed j) (GlobalQ.wideSeed j) 80 5 := by
    rw [group_eq,plan,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  have hl : groupSum C 65 = block C (2*Fine.scale) GlobalQ.endWidth 50 8 := by
    rw [group_eq];rfl
  rw [upto,Finset.sum_range_succ,hl,show 65 = 61+4 by decide,
    Finset.sum_range_add,total,MomentSum.chain,MomentSum.chain]
  exact congrArg (· + _) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj => hs j (Finset.mem_range.mp hj))
    (Finset.sum_congr rfl fun j hj => hw j (Finset.mem_range.mp hj)))

theorem costs_eq : costs 66 = 7840 := by
  rw [costs,Finset.sum_range_succ,show 65 = 61+4 by decide,Finset.sum_range_add]
  have hs : (∑ j ∈ Finset.range 61, (plan j).count * 8) =
      ∑ _j ∈ Finset.range 61, 10 * 8 := by
    exact Finset.sum_congr rfl fun j hj => by rw [plan,if_pos (Finset.mem_range.mp hj)]
  have hw : (∑ j ∈ Finset.range 4, (plan (61+j)).count * 8) =
      ∑ _j ∈ Finset.range 4, 80 * 8 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [plan,if_neg (by omega),if_pos (by omega)]
  rw [hs,hw,Finset.sum_const,Finset.sum_const,Finset.card_range,Finset.card_range]
  rfl

end
end VortexM2.Boxes
