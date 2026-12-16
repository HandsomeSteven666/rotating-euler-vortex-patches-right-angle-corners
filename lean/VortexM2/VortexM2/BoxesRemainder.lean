import VortexM2.BoxesJoin

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

theorem partial_to (ht : Partial C D j n a b) (ha : a = x) (hb : b = y) :
    Partial C D j n x y := by
  subst x y
  exact ht

def Pending (C D : ℕ → ℤ) (a b : ℤ) (n : ℕ) (c d : ℤ) :=
  Both (7840-costs n) (total C - upto C n) (total D - upto D n) (a-c) (b-d)

theorem costs_le (hn : n ≤ 66) : costs n ≤ 7840 := by
  rw [← costs_eq,costs,costs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun _ _ _ => Nat.zero_le _)

theorem stitch (hn : n ≤ 66) (ht : Head C D n c d) (hr : Pending C D a b n c d) :
    Covered C D a b := by
  have he := Both.add ht hr
  have hh (u v : ℤ) : u + (v-u) = v := by ring
  simp only [Nat.add_sub_of_le (costs_le hn),hh] at he
  exact he

theorem done (ht : Head C D 66 a b) : Covered C D a b := by
  rw [Head,costs_eq,sum_eq,sum_eq] at ht
  exact ht

end
end VortexM2.Boxes
