import VortexM2.PolarPacket

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

set_option maxRecDepth 6000 in
theorem verified {ds : List ℕ} {d : ℕ} (ht : ∀ t : Fin 67, matchesAt c e j ds t)
    (hm : margin e j ds d) : Check c e j d := by
  have hp : 0 ≤ stride := by unfold stride; positivity
  have hd : (denom:ℤ) = stride * 2^96 := by decide +kernel
  have hh := error_sum ht
  have he : |total c e j + FastQ.edge e j * stride| ≤
      (|centerSum ds + FastQ.edge e j| + 67) * stride := by
    rw [show total c e j + FastQ.edge e j * stride =
      (centerSum ds + FastQ.edge e j)*stride + (total c e j - centerSum ds*stride) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp,add_mul]
    exact add_le_add le_rfl hh
  unfold Check
  rw [hd,← mul_assoc (FastQ.edge e j),← add_mul, abs_mul,
    abs_of_pos (by positivity : (0:ℤ)<2^96)]
  unfold margin at hm
  calc
    _ ≤ (|centerSum ds + FastQ.edge e j| + 67) * stride * 2^96 * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by norm_num)) (Int.natCast_nonneg d)
    _ = ((|centerSum ds + FastQ.edge e j| + 67) * d) * (stride*2^96) := by ring
    _ ≤ 67*24*2^96 * (stride*2^96) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hp (by positivity))
    _ = _ := by ring

end
end VortexM2.Polar
