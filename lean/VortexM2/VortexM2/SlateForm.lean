import VortexM2.SlateInteger

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def form (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Finset.range n, f i * (radix:ℤ)^i
def rep (f : ℕ → ℤ) (x : ℕ) := (x:ℤ) = form 91 f
def bounded (n : ℕ) (f : ℕ → ℤ) := ∀ i < n, 0 ≤ f i ∧ f i < (radix:ℤ)
def digits (f : ℕ → ℤ) := bounded 91 f

variable {f g : ℕ → ℤ}

theorem evaluate_eq (f : ℕ → ℤ) (n : ℕ) : evaluate f n = form n f := by
  induction n with
  | zero => simp [evaluate,form]
  | succ n ih => rw [evaluate,ih];simp only [form,Finset.sum_range_succ]

theorem addUp_eq (f : ℕ → ℤ) (n : ℕ) :
    addUp f n = ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,Finset.sum_range_succ]

theorem form_add (n : ℕ) (f g : ℕ → ℤ) :
    form n (fun i => f i + g i) = form n f + form n g := by
  simp only [form,add_mul,Finset.sum_add_distrib]

theorem form_sub (n : ℕ) (f g : ℕ → ℤ) :
    form n (fun i => f i - g i) = form n f - form n g := by
  simp only [form,sub_mul,Finset.sum_sub_distrib]

theorem form_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    form n (fun i => c * f i) = c * form n f := by
  simp only [form,mul_assoc,Finset.mul_sum]

theorem form_nn (h : ∀ i < n, 0 ≤ f i) : 0 ≤ form n f := by
  exact Finset.sum_nonneg (fun _ hi => mul_nonneg (h _ (Finset.mem_range.mp hi)) (by positivity))

theorem form_head (n : ℕ) (f : ℕ → ℤ) :
    form (n+1) f = f 0 + (radix:ℤ) * form n (fun i => f (i+1)) := by
  unfold form
  rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ];ring)

theorem form_truncate (n : ℕ) (f : ℕ → ℤ) :
    form (n+1) f = form n f + f n * (radix:ℤ)^n := by rw [form,form,Finset.sum_range_succ]

theorem width_pos : 0 < radix := by decide +kernel
theorem width_gt : 1 < radix := by decide +kernel

theorem geom (n : ℕ) :
    form n (fun _ => 1) * ((radix:ℤ)-1) = (radix:ℤ)^n-1 := by
  induction n with
  | zero => simp [form]
  | succ n ih => rw [form_truncate,pow_succ];linear_combination ih

theorem ones_eq : (ones:ℤ) = form 91 (fun _ => 1) := by
  apply mul_right_cancel₀ (show (radix:ℤ)-1 ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast width_gt.ne'))
  rw [geom]
  decide +kernel

theorem rep_const (c : ℕ) : rep (fun _ => (c:ℤ)) (c*ones) := by
  rw [rep,Nat.cast_mul,ones_eq,← form_mul]
  simp only [mul_one]

end
end VortexM2.Slate
