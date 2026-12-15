import VortexM2.SharpCoordinate

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Wall

def cert (m : ℕ) (a b c : ℤ) :=
  Wall.test (Wall.mul (-1) (config m).low) ((-a)*tick) 33 3 &&
  Wall.test (config m).high (b*tick) 33 3 &&
  Wall.test (Wall.mul (-1) (config m).high) ((-c)*tick) 33 3

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem cert5 : cert 5 9860 10037 10050 = true := by decide +kernel
theorem cert6 : cert 6 9709 9956 9975 = true := by decide +kernel
theorem cert7 : cert 7 9638 9858 9903 = true := by decide +kernel
theorem cert8 : cert 8 9540 9827 9900 = true := by decide +kernel

theorem local_bounds {a b c : ℤ} (h : cert m a b c = true) (hd : d ∈ Zone) :
    Cell.bot m d ≤ centerA d*(a/10000) - bump (config m) d ∧
    Cell.top m d ∈ Icc (centerA d*(b/10000) + bump (config m) d)
      (centerA d*(c/10000) + bump (config m) d) := by
  have hz : centerZ d ∈ Icc ((↑(3:ℕ):ℝ)/↑(33:ℕ)) (((↑(3:ℕ):ℝ)+1)/↑(33:ℕ)) := by
    norm_num
    constructor <;> linarith [coord_lo hd,coord_hi (span hd)]
  simp only [cert,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hr := Wall.test_ok h1 (by decide) hz
  have hs := Wall.test_ok h2 (by decide) hz
  have ht := Wall.test_ok h3 (by decide) hz
  rw [mul_val] at hr ht
  have he := phase (span hd)
  have hu : d ∈ Icc 0 Real.pi := ⟨he.1.le,he.2⟩
  have hp := (half_pos he.1).le.trans (qrange hu).1
  norm_num [tick] at hr hs ht
  rw [Cell.bot,Cell.top,evalL _ hu,evalU _ hu,Wall.base,Wall.base]
  refine ⟨sub_le_sub (mul_le_mul_of_nonneg_left ?_ hp) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left ?_ hp) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left ?_ hp) le_rfl⟩
  · unfold Wall.P unit
    push_cast
    linarith only [hr]
  · unfold Wall.P unit
    push_cast
    linarith only [hs]
  · unfold Wall.P unit
    push_cast
    linarith only [ht]

end
end VortexM2.Sharp
