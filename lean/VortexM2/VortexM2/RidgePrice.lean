import VortexM2.RidgeNodes
import VortexM2.CeilingAbsolute

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem dyadic_price (hx : 0 < x) (n : ℕ) :
    x * (1 + Real.log (128/x)) ≤ x*n*(7/10) + 128/2^n := by
  have hi := mul_le_mul_of_nonneg_left (tangent (show 0 < 128/x by positivity) n) hx.le
  have ht := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by
    linarith only [Real.log_two_lt_d9]) (mul_nonneg hx.le (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  have he : x*(128/x/2^n) = 128/2^n := by rw [← mul_div_assoc,mul_div_cancel₀ _ hx.ne']
  linarith only [hi,ht,he]

theorem price_le (hj : 0 < j) : 80 * (j:ℝ) * (1+Real.log (128/j)) ≤ price j := by
  have hh := dyadic_price (show (0:ℝ) < j by exact_mod_cast hj)
  unfold price
  push_cast
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · have h := hh 0
    norm_num at h
    linarith only [h]
  · have h := hh 1
    norm_num at h
    linarith only [h]
  · have h := hh 2
    norm_num at h
    linarith only [h]
  have h := hh 3
  norm_num at h
  linarith only [h]

theorem need_le (hj : 0 < j) :
    80 * (j:ℝ) * endpointWeight (node j) ≤ need j := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have he : Real.pi / node j = (128/(j:ℝ))^3 := by
    rw [node,tick,div_pow]
    field_simp
    ring
  rw [endpointWeight,he,Real.log_pow,Nat.cast_ofNat,need]
  refine le_trans ?_ (le_trunc _ _)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [price_le hj]

theorem norm_le (hd : d ∈ Ioc 0 Real.pi) (hj : j ∈ Ioc 0 128) (hx : d ≤ node j) :
    d * endpointWeight d ≤ tick * ((j:ℝ)^2 * need j / 80) := by
  refine (Ceiling.scale_mono (range_node hj) ⟨hd.1,hx⟩).trans ?_
  unfold node at *
  have ht := mul_le_mul_of_nonneg_left (need_le hj.1) (mul_nonneg tick_pos.le (sq_nonneg (j:ℝ)))
  unfold node at ht
  linarith only [ht]

end
end VortexM2.Ridge
