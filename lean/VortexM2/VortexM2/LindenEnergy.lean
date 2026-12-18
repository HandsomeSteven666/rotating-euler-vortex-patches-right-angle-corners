import VortexM2.LindenPanel

open Set hiding prod
namespace VortexM2.Linden
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Ginkgo (bits width Code Rep weight rate packed change boundD boundJ enough)

def energy (z : Code j) :=
  decide (2*z.r.dx < width j) && decide (2*z.i.dx < width j) &&
    decide (z.r.cost^2+z.i.cost^2 ≤ (6*2^96)^2)

def sized (j : ℕ) (z : Ginkgo.Tile) :=
  enough (packed j z.d) (boundD j) && enough (change j z.d) (Ginkgo.weight j*boundJ j) &&
  energy (packed j z.h) && enough ((rate j z.h).scale 32) (Ginkgo.weight j*14)

theorem energy_ok {z : Code j} {f : ℝ → ℝ → ℂ}
    (hu : Rep z 96 f) (hc : energy z = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) : ‖f x y‖ ≤ 6 := by
  simp only [energy,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr := Ginkgo.cost hu.re hc.1.1 hx hy
  have hi := Ginkgo.cost hu.im hc.1.2 hx hy
  have ht : (z.r.cost:ℝ)^2+(z.i.cost:ℝ)^2 ≤ (6*2^96)^2 := by exact_mod_cast hc.2
  have hh := (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hr 2)
    (pow_le_pow_left₀ (abs_nonneg _) hi 2)).trans ht
  rw [sq_abs,sq_abs] at hh
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 6)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [hh]

end
end VortexM2.Linden
