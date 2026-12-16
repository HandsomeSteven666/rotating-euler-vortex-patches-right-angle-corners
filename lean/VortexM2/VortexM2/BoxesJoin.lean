import VortexM2.BoxesOrder

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

theorem Both.add {u v : ℤ} (h₁ : Both m x y a b) (h₂ : Both n u v c d) :
    Both (m+n) (x+u) (y+v) (a+c) (b+d) :=
  ⟨Near.add h₁.1 h₂.1,Near.add h₁.2 h₂.2⟩

def Partial (C D : ℕ → ℤ) (j n : ℕ) (a b : ℤ) :=
  Both (n*8) (portionSum C j n) (portionSum D j n) a b

theorem empty (C D : ℕ → ℤ) (j : ℕ) : Partial C D j 0 0 0 := by
  simp [Partial,Both,Near,portionSum]

theorem take (ht : Partial C D j i a b) (hp : panel C D (site j i) c d) :
    Partial C D j (i+1) (a+c) (b+d) := by
  unfold Partial portionSum at *
  rw [Finset.sum_range_succ,Finset.sum_range_succ,add_mul,one_mul]
  exact Both.add ht hp

def Interval (C D : ℕ → ℤ) (j : ℕ) (a b : ℤ) :=
  Partial C D j (plan j).count a b

theorem interval (ht : Partial C D j (plan j).count a b) (ha : a = x) (hb : b = y) :
    Interval C D j x y := by
  subst x y
  exact ht

def Head (C D : ℕ → ℤ) (n : ℕ) (a b : ℤ) :=
  Both (costs n) (upto C n) (upto D n) a b

theorem zero (C D : ℕ → ℤ) : Head C D 0 0 0 := by
  simp [Head,Both,costs,upto,Near]

theorem advance (ht : Head C D n a b) (hi : Interval C D n c d) :
    Head C D (n+1) (a+c) (b+d) := by
  unfold Head costs upto at *
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  exact Both.add ht hi

theorem sum_to (ht : Head C D n a b) (ha : a = x) (hb : b = y) :
    Head C D n x y := by
  subst x y
  exact ht

end
end VortexM2.Boxes
