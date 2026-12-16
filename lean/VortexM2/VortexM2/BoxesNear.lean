import VortexM2.ScaleExpFixed

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

def stride : ℤ := 400 * 2^1056
def Near (n : ℕ) (x a : ℤ) := |x - a*stride| ≤ (n:ℤ)*stride

theorem Near.add (hx : Near m x a) (hy : Near n y b) :
    Near (m+n) (x+y) (a+b) := by
  rw [Near,Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Near.sum {ι : Type} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, Near n (f i) (g i)) :
    Near (s.card*n) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Near,Finset.sum_mul,← Finset.sum_sub_distrib,Nat.cast_mul,mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold Near at h
  have he := Finset.sum_le_sum h
  rwa [Finset.sum_const,nsmul_eq_mul] at he

def fits (d : ℕ) (z α pad : ℤ) :=
  decide (|FastQ.ten*z-α*d| + FastQ.ten*pad ≤ 5000*(d:ℤ))

theorem within {z α pad : ℤ} (hx : |x-z| ≤ pad) (ht : fits n z α pad = true) :
    check n x α = true := by
  rw [fits,decide_eq_true_eq] at ht
  rw [check,decide_eq_true_eq]
  have hp : 0 ≤ FastQ.ten := by unfold FastQ.ten;positivity
  rw [show FastQ.ten*x-α*n = (FastQ.ten*z-α*n) + FastQ.ten*(x-z) by ring]
  refine (abs_add_le _ _).trans (le_trans ?_ ht)
  rw [abs_mul,abs_of_nonneg hp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hp)

end
end VortexM2.Boxes
