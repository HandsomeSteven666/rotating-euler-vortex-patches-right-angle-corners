import VortexM2.AucubaBridge

open Set hiding prod
namespace VortexM2.Aucuba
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

namespace Compact
open Ginkgo (weight)
set_option exponentiation.threshold 2048
variable {f : ℝ → ℝ → ℂ} {z : Code j} {b c : ℕ}

theorem tiny_bound (hu : Rep z c f) (ht : tiny b z = true)
    (hm : (3/2)*(slots j:ℝ)*2^b ≤ 2^c*ε)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ ε := by
  rw [tiny,Bool.and_eq_true] at ht
  have ha := hu.re.bound ht.1 hx hy
  have hb := hu.im.bound ht.2 hx hy
  have h : (0:ℝ) < 2^c := by positivity
  push_cast at ha hb
  have he := add_le_add (pow_le_pow_left₀ (abs_nonneg _) ha 2)
    (pow_le_pow_left₀ (abs_nonneg _) hb 2)
  rw [sq_abs,sq_abs] at he
  apply le_of_mul_le_mul_left _ h
  refine le_trans ?_ hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [he,sq_nonneg ((slots j:ℝ)*2^b)]

theorem charged {i : ℕ} (hu : Rep z c (fun x y => (weight i:ℂ)*f x y))
    (ht : tiny b z = true)
    (hm : (3/2)*(slots j:ℝ)*2^b ≤ 2^c*((weight i:ℝ)*ε))
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ ε := by
  have hh := tiny_bound hu ht hm hx hy
  have hl : 0 < (weight i:ℝ) := Laurel.pos i
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hh
  exact le_of_mul_le_mul_left hh hl

end Compact

end
end VortexM2.Aucuba
