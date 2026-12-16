import VortexM2.BoundaryLogModePair

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

theorem scale_mode (hb : 0 < b) (h : ℝ) (m j : ℕ) (c : ℂ) (r : ℝ) :
    mode (width m h) c r j = (((h/b)^j:ℝ):ℂ)*mode (width m b) c r j := by
  have he : width m h = h/b*width m b := by
    unfold width
    rw [← mul_div_assoc,div_mul_cancel₀ _ hb.ne']
  rw [he,mode,mode,pole,pole]
  push_cast
  rw [mul_assoc ((h:ℂ)/b),mul_div_assoc,mul_pow]
  ring

theorem scale_modes (hb : 0 < b) (h : ℝ) (m j : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    modes m F h x j = (h/b)^j*modes m F b x j := by
  unfold modes
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [scale_mode hb,Complex.re_ofReal_mul]

theorem split (hm : 1 ≤ m) (hf : Measurable F) (hh : 0 < h)
    (hl : h ≤ b) (hb : b ≤ Real.pi) (j : ℕ) :
    moment m F h j =
      (∫ s in h..b, modes m F h s j)+(h/b)^j*moment m F b j := by
  have hp := hh.trans_le hl
  rw [moment_interval hh (hl.trans hb),moment_interval hp hb,
    ← intervalIntegral.integral_add_adjacent_intervals (mode_interval hm hf hh le_rfl hl hb j)
      (mode_interval hm hf hh hl hb le_rfl j)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => scale_modes hp h m j F s

def advance (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (h b x : ℝ) :=
  Moments.value (fun s => modes m F h s j) h (b-h) + (h/b)^j*x

theorem contract (hh : 0 < h) (hl : h ≤ b) (j : ℕ) (x y : ℝ) :
    |(h/b)^j*x-(h/b)^j*y| ≤ |x-y| := by
  have hp := hh.trans_le hl
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (h/b)^j)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hl))

end
end VortexM2.Relay
