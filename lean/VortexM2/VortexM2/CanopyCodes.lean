import VortexM2.CanopyTable

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open RootGrid

def read (r : ℕ → ℤ) (j : ℕ) := (r j:ℝ)/2^96

def Checked (F : ℝ → ℝ) (r : ℕ → ℤ) : Prop :=
  ∀ j < 112, |samples F (node 112 j)-read r j| ≤ 1/2^80

def canonical (F : ℝ → ℝ) (j : ℕ) : ℤ := ⌊samples F (node 112 j)*2^96+1/2⌋

theorem canonical_checked (F : ℝ → ℝ) : Checked F (canonical F) := by
  intro j _
  have hl := Int.floor_le (samples F (node 112 j)*2^96+1/2)
  have hu := Int.lt_floor_add_one (samples F (node 112 j)*2^96+1/2)
  rw [read,canonical,abs_le]
  constructor <;> linarith only [hl,hu]

def lookup (r : ℕ → ℤ) (L : ℝ) :=
  ∑ j ∈ Finset.range 112, Hol.basis 112 j (parameter L)*read r j

variable {r₀ : ℕ → ℤ}

theorem weights_error (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1)
    {f : ℕ → ℝ} (he : ∀ j < 112, |f j| ≤ 1/2^80) :
    |∑ j ∈ Finset.range 112, Hol.basis 112 j x*f j| ≤ 1/2^76 := by
  have hh := Hol.energy_bound (n:=112) (by decide) hx
  have hf : (∑ j ∈ Finset.range 112, (f j)^2) ≤ 112*(1/2^80:ℝ)^2 := by
    have hs := Finset.sum_le_sum (s:=Finset.range 112) (fun j hj =>
      pow_le_pow_left₀ (abs_nonneg _) (he j (Finset.mem_range.mp hj)) 2)
    simpa only [sq_abs,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] using hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => Hol.basis 112 j x) f).trans
    ((mul_le_mul hh hf (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) two_pos.le).trans
      (by norm_num))

theorem table_round (hf : Checked F r₀) (hl : L ∈ Icc (78:ℝ) 128) :
    |compressed F L-lookup r₀ L| ≤ 1/2^76 := by
  rw [compressed,Hol.weights,lookup,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact weights_error _ (inside hl) (f:=fun j => samples F (node 112 j)-read r₀ j) hf

end
end VortexM2.Canopy
