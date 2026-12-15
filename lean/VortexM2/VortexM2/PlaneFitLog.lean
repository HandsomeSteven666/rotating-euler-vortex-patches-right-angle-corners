import VortexM2.PlaneFitSide

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}

theorem log_upper (ha : side a) (hb : side b) (x : ℝ) :
    Flat.logN a x - Flat.logN b x ≤ 2 * (|a-b|/gap) := by
  let K := 1 + |a-b|/gap
  have hk : 1 ≤ K := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) gi.le)
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hl : |a| ≤ K * |b| := by
    have hh := mul_le_mul_of_nonneg_left hb.1 (div_nonneg (abs_nonneg (a-b)) gi.le)
    rw [div_mul_cancel₀ _ gi.ne'] at hh
    have he := abs_add_le (a-b) b
    rw [sub_add_cancel] at he
    unfold K
    linarith only [hh, he]
  have hn : Flat.norm2 a x ≤ K^2 * Flat.norm2 b x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    unfold Flat.norm2
    rw [mul_add]
    exact add_le_add hh (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hk))
  have hh := Real.log_le_log (Flat.norm_pos (side_ne ha) x) hn
  rw [Real.log_mul (by positivity) (Flat.norm_pos (side_ne hb) x).ne',
    Real.log_pow,Nat.cast_ofNat] at hh
  have ht : Real.log K ≤ |a-b|/gap := (Real.log_le_sub_one_of_pos hp).trans_eq
    (by unfold K; ring)
  unfold Flat.logN
  linarith only [hh,ht]

theorem log_dist (ha : side a) (hb : side b) (x : ℝ) :
    |Flat.logN a x - Flat.logN b x| ≤ 2 * (|a-b|/gap) := by
  have hh := log_upper hb ha x
  rw [abs_sub_comm] at hh
  exact abs_le.mpr ⟨by linarith only [hh], log_upper ha hb x⟩

theorem anti_side (ha : side a) (hb : side b) (hx : x ∈ span) :
    |logAnti a x - logAnti b x| ≤ 2 * (|a-b|/gap) * (5*R) := by
  have h := (Flat.logNc (side_ne ha)).intervalIntegrable (μ:=volume) 0 x
  have h' := (Flat.logNc (side_ne hb)).intervalIntegrable (μ:=volume) 0 x
  have hi : ∀ v ∈ uIoc 0 x, ‖Flat.logN a v - Flat.logN b v‖ ≤ 2 * (|a-b|/gap) :=
    fun v _ => by rw [Real.norm_eq_abs]; exact log_dist ha hb v
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [intervalIntegral.integral_sub h h', Primitive.log_integral (side_ne ha),
    Primitive.log_integral (side_ne hb), show logAnti a 0 = 0 by simp [Primitive.logAnti],
    show logAnti b 0 = 0 by simp [Primitive.logAnti], sub_zero,sub_zero,sub_zero,
    Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left (inside hx) (by unfold gap; positivity))

end
end VortexM2.PlaneFit
