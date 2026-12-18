import VortexM2.ShortFitSlope
import VortexM2.ShortFitInteger

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

variable {c : ℕ → ℤ}

def Matches (p : List ℤ) (c : ℕ → ℤ) : Prop :=
  p.length ≤ 112 ∧ ∀ j < 112, |Canopy.read c j-value p (node 112 j)| ≤ 1/2^68

theorem matches_of_guard (hp : p.length = 23) (hm : Density.mass p ≤ 2*scale)
    (ht : ∀ j : Fin 112, Test p c j) : Matches p c := by
  refine ⟨by omega,fun j hj => ?_⟩
  have hs : size p ≤ 2 := by
    have he : (Density.mass p:ℝ) ≤ 2*(scale:ℝ) := by exact_mod_cast hm
    rw [size,div_le_iff₀ (by positivity)]
    simpa only [scale,Nat.cast_pow,Nat.cast_ofNat] using he
  have ha := arg_mem (zi j) (by have h : zi j + 1 < 2*scale := (gridCheck ⟨j,hj⟩).2.1;omega)
  have he := lipschitz (abs_le.mpr (node_mem 112 j)) (abs_le.mpr ha) p
  have hb := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) p.length)
  have hv := he.trans (mul_le_mul hb (node_error hj) (abs_nonneg _) (by positivity))
  rw [hp] at hv
  have hc := test_bound (j:=j) (ht ⟨j,hj⟩)
  rw [abs_sub_comm]
  exact (abs_sub_le _ _ _).trans ((add_le_add hv hc).trans (by norm_num))

end
end VortexM2.ShortFit
