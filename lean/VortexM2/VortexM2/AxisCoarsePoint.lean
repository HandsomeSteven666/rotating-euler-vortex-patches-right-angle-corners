import VortexM2.AxisCrude

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {P : ℝ → ℝ}

structure SmallRatio (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  bound : ∀ s ∈ Ioc 0 Real.pi, |P s| ≤ 10^10

theorem coarse_point (hm : 2 ≤ m) (hf : Ridge.Data F) (hp : SmallRatio P)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    |Margin.base m F P d s| ≤ |coarse (d,s)| ∧
    |P d * (s * Low.density m F d s)| ≤ |coarse (d,s)| := by
  have ha := hf.range d hd
  have hb := hf.range s hs.1
  have he : |weight m (F s)*kernelW d (F d) s (F s)| ≤ Motion.env d s :=
    hw ⟨hd.1.le,hd.2⟩ hs (by rw [abs_of_nonneg ha.1];exact ha.2) hb.1 hb.2
  have hz := (abs_nonneg _).trans he
  have hl : 0 ≤ height m (F d) := div_nonneg (sub_nonneg.mpr (weight_le _ ha.1)) (by positivity)
  have hu := (sub_nonneg.mp (height_gap hm ha.1).1).trans ha.2
  have hx : 0 ≤ 2*height m (F d) := mul_nonneg two_pos.le hl
  have hw' := mul_le_mul (show 2*height m (F d) ≤ 32/5 by linarith only [hu])
    (Sector.hu (m:=m) hs.1 hb.1) (mul_nonneg hs.1.1.le (abs_nonneg _)) (by norm_num)
  have hc : |s*Low.density m F d s| ≤ 4*Motion.env d s + 100 := by
    rw [abs_mul,abs_of_pos hs.1.1,Low.density,K,mul_sub,
      mul_left_comm (weight m (F s)) (2*height m (F d))]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.1.le).trans ?_
    rw [abs_mul (2*height m (F d)),abs_of_nonneg hx]
    linarith only [hw',Real.pi_lt_four,mul_le_mul_of_nonneg_left he hs.1.1.le,
      mul_le_mul_of_nonneg_right (hs.1.2.trans Real.pi_lt_four.le) hz]
  constructor
  · rw [Margin.base,mul_assoc,abs_mul]
    refine le_trans ?_ (le_abs_self _)
    refine mul_le_mul (hp.bound d hd) ?_ (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_pos hd.1]
    exact (mul_le_mul (hd.2.trans Real.pi_lt_four.le) he (abs_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_right (by norm_num))
  rw [abs_mul]
  exact (mul_le_mul (hp.bound d hd) hc (abs_nonneg _) (by positivity)).trans (le_abs_self _)

theorem pair_point (hm : 2 ≤ m) (hf : Ridge.Data F) (hp : SmallRatio P)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    |Margin.integralTerm m F P d s| ≤ |coarse (d,s)| + |coarse (s,d)| := by
  have ht : Regular s d := ⟨hd,Ne.symm hs.2.1,fun h => hs.2.2 (by linarith only [h])⟩
  have he : Margin.integralTerm m F P d s =
      Margin.base m F P d s - P s * (d * Low.density m F s d) := by
    change _ = Margin.base m F P d s - P s * (d * (Margin.w m F d *
      (Margin.W F s d - 2 * height m (F s) * kernelU d (F d))))
    rw [Margin.reverse F d s]
    unfold Margin.integralTerm Margin.base
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (coarse_point hm hf hp hd hs).1
    (coarse_point hm hf hp hs.1 ht).2)

end
end VortexM2.Axis
