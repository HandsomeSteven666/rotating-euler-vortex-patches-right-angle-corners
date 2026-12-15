import VortexM2.RidgeCorners

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem benefit_le (h : Frame D c a) (g : Frame S k b) (hx : 0 < H c a k b) :
    (benefit D S:ℝ) ≤ U*(4*a^2*b^2*sq c*sq k/(H c a k b)^2) := by
  have hh : (benefit D S:ℝ)*(ceiling D S:ℝ)^2 ≤
      4*(D.a:ℝ)^2*(S.a:ℝ)^2*(sine D:ℝ)*(sine S:ℝ)*U := by
    unfold benefit
    exact_mod_cast Nat.div_mul_le_self _ _
  have ht : 0 ≤ sq c := (Nat.cast_nonneg _).trans h.sine_le
  have hk : 0 ≤ sq k := (Nat.cast_nonneg _).trans g.sine_le
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hx),mul_comm U]
  refine le_trans ?_ (le_trans hh ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (H_le h g) 2) (Nat.cast_nonneg _)
  gcongr
  · exact h.expo.1
  · exact g.expo.1
  · exact h.sine_le
  exact g.sine_le

end
end VortexM2.Ridge
