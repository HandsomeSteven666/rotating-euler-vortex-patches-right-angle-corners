import VortexM2.WindowBound

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem moved_le (ha : |a| ≤ 3) (hp : p ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 4) :
    |moved a p b| ≤ 80 := by
  have hx : |b-p| ≤ 4 := by rw [abs_le];constructor <;> linarith [hb.1,hb.2,hp.1,hp.2]
  have hy : |-p| ≤ 4 := by rw [abs_neg,abs_of_nonneg hp.1];linarith [hp.2]
  exact (abs_sub _ _).trans ((add_le_add (anti ha hx) (anti ha hy)).trans (by norm_num))

theorem plane_le (hp : p ∈ Icc (0:ℝ) 2) (hu : u ∈ Icc (0:ℝ) 2)
    (hq : a ∈ Icc (0:ℝ) 2) : |Primitive.plane p u a| ≤ 256 := by
  have hb : u*a ∈ Icc (0:ℝ) 4 := ⟨mul_nonneg hu.1 hq.1,
    (mul_le_mul hu.2 hq.2 hq.1 two_pos.le).trans (by norm_num)⟩
  have ha := anti (show |u| ≤ 3 by rw [abs_of_nonneg hu.1];linarith [hu.2])
    (show |u*a| ≤ 4 by rw [abs_of_nonneg hb.1];exact hb.2)
  have hm := moved_le (show |u-1| ≤ 3 by rw [abs_le];constructor <;> linarith [hu.1,hu.2]) hp hb
  have hn := moved_le (show |u+1| ≤ 3 by rw [abs_le];constructor <;> linarith [hu.1,hu.2]) hp hb
  have ht : |p*(2*Real.log (1+a^2))| ≤ 16 := by
    have hl := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg a) : 1 ≤ 1+a^2)
    have h : Real.log (1+a^2) ≤ 4 := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2),
        pow_le_pow_left₀ hq.1 hq.2 2]
    rw [abs_of_nonneg (mul_nonneg hp.1 (mul_nonneg two_pos.le hl))]
    exact (mul_le_mul hp.2 (mul_le_mul_of_nonneg_left h two_pos.le)
      (mul_nonneg two_pos.le hl) two_pos.le).trans (by norm_num)
  unfold Primitive.plane
  have hz : |2*logAnti u (u*a)| ≤ 80 := by
    rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    linarith only [ha]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hz hm)) hn)) ht).trans (by norm_num))


theorem qs (hg : Frame P G Y) (hz : z ∈ Flat.chart) (hu : u ∈ Ioc 0 R) :
    mellinQ P z ∈ Icc (0:ℝ) 2 ∧ Flat.profile P z u ∈ Icc (0:ℝ) 2 :=
  ⟨Flat.q_bound hg ⟨hz.1,hz.2.trans (by norm_num)⟩,
    Flat.q_bound hg (shift_range hz (Real.log_le_log hu.1 hu.2))⟩

end
end VortexM2.Window
