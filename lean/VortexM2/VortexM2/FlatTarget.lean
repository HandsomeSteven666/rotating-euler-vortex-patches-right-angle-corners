import VortexM2.FlatTranslate

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem radial_int (hu : 0 < u) (hb : b ∈ Icc 0 (5*u)) :
    |∫ v in (0:ℝ)..b, radial u v| ≤ 10 := by
  rw [← Real.norm_eq_abs]
  have he : ∀ v ∈ uIoc 0 b, ‖radial u v‖ ≤ 2/u := fun v _ => by
    rw [Real.norm_eq_abs];exact radial_le hu v
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans ?_
  rw [sub_zero,abs_of_nonneg hb.1,div_mul_eq_mul_div,div_le_iff₀ hu]
  linarith only [hb.2]

theorem u_bounds (hu : u ∈ Ioc 0 R) :
    |u-1| ≤ 2*R ∧ |u+1| ≤ 2*R := by
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith [big,hu.1],by linarith [big,hu.2]⟩,
    ⟨by linarith [big,hu.1],by linarith [big,hu.2]⟩⟩

theorem target_error (hu : u ∈ Ioc 0 R) (hn : u ≠ 1)
    (hp : p ∈ Icc (0:ℝ) 2) (ht : t ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc 0 (5*u)) :
    |(∫ v in (0:ℝ)..b, M2Tail.euclidean p u v) -
     (∫ v in (0:ℝ)..b, M2Tail.euclidean t u v)| ≤ 2*hull u * |p-t| := by
  have hv : b ∈ Icc 0 (5*R) := ⟨hb.1,by linarith only [hb.2,hu.2]⟩
  have ha := moving_diff (sub_ne_zero.mpr hn) (u_bounds hu).1 hp ht hv
  have hc := moving_diff (add_pos hu.1 zero_lt_one).ne' (u_bounds hu).2 hp ht hv
  have hd := mul_le_mul_of_nonneg_left (radial_int hu.1 hb) (abs_nonneg (p-t))
  rw [← abs_mul] at hd
  rw [part_eq hu.1 hn,part_eq hu.1 hn,hull,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hd).1,(abs_le.mp hd).2,abs_nonneg (p-t),
    mul_le_mul_of_nonneg_right (fee_lo u) (abs_nonneg (p-t))]

end
end VortexM2.Flat
