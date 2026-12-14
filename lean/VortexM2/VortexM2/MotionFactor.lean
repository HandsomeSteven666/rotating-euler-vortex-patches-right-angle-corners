import VortexM2.MotionEnvelope

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

theorem w_lip (hm : 2 ≤ m) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |weight m z - weight m y| ≤ |z-y| := by
  rw [weight,weight,neg_mul,neg_mul]
  have h := rate hm
  apply (abs_exp_neg_sub_le (mul_nonneg h.1.le hz) (mul_nonneg h.1.le hy)).trans
  rw [← mul_sub,abs_mul,abs_of_pos h.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2

theorem h_lip (hm : 2 ≤ m) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |height m u - height m t| ≤ |u-t| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := height m) (f' := weight m) (C := 1) (s := Ici 0)
      (fun z _ => (dh (by omega) z).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs,abs_of_pos (show 0 < weight m z from Real.exp_pos _)]
        exact weight_le m hz) (convex_Ici 0) ht hu

def change (m : ℕ) (t : ℝ) := height m t - correctionH t

theorem h_range (hm : 2 ≤ m) (ht : t ∈ Icc 0 (2*d)) : |height m t| ≤ 2*d := by
  have h : 0 ≤ height m t := div_nonneg (sub_nonneg.mpr (weight_le m ht.1)) (rate hm).1.le
  rw [abs_of_nonneg h]
  linarith only [(height_gap hm ht.1).1,ht.2]

theorem gap (hm : 2 ≤ m) (ht : t ∈ Icc 0 (2*d)) : |change m t| ≤ 2*d^2 := by
  unfold change
  have h := height_gap hm ht.1
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,correctionH_le_height t,
    height_minus_correction_le_quad ht.1,pow_le_pow_left₀ ht.1 ht.2 2]

theorem gap_lip (hm : 2 ≤ m) (ht : t ∈ Icc 0 (2*d)) (hu : u ∈ Icc 0 (2*d))
    (he : |u-t| ≤ radius34*d) :
    |change m u-change m t| ≤ 2*radius34*d^2 := by
  have hh : |change m u-change m t| ≤ 2*d*|u-t| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := change m) (f' := fun x => weight m x - Real.exp (-x)) (C := 2*d)
        (s := Icc 0 (2*d)) (fun z _ =>
          ((dh (by omega) z).sub (correctionH_deriv z)).hasDerivWithinAt)
        (fun z hz => by
          simp only [Real.norm_eq_abs,weight,neg_mul]
          apply (abs_exp_neg_sub_le (mul_nonneg (rate hm).1.le hz.1) hz.1).trans
          rw [abs_le]
          constructor <;> linarith only [hz.1,hz.2,mul_nonneg (rate hm).1.le hz.1,
            mul_le_mul_of_nonneg_right (rate hm).2 hz.1]) (convex_Icc 0 (2*d)) ht hu
  linarith only [hh,mul_le_mul_of_nonneg_left he (ht.1.trans ht.2)]

theorem ub (hs : s ∈ Ioc 0 Real.pi) (hy : 0 < y) : s*|kernelU s y| ≤ 12 := by
  rw [abs_of_nonneg (kernelU_height_nonneg hy)]
  have he := mul_le_mul_of_nonneg_left (kernelU_le_three_add_two_div (y := y) hs.1 hs.2) hs.1.le
  rw [mul_add,mul_div_cancel₀ _ hs.1.ne'] at he
  linarith only [he,hs.2,Real.pi_lt_d2]

theorem du (hs : s ∈ Ioc 0 Real.pi) (hh : |z-y| ≤ radius34*s) :
    s*|kernelU s z-kernelU s y| ≤ 5*radius34 := by
  have h := (kernelU_vertical_lipschitz hs.1 hs.2).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  refine (mul_le_mul_of_nonneg_left h hs.1.le).trans_eq ?_
  field_simp [hs.1.ne']
  ring

end
end VortexM2.Motion
