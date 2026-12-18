import VortexM2.PetalMotion

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sepal (exponent expo)

theorem last_mem : (128:ℝ) ∈ Icc (knot 9) (knot (9+1)) := by norm_num [knot]

theorem tiny (hm : m ∈ Icc 2 3) : angle m 128 ≤ 1/2^126 := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hp : (2:ℝ)^128 ≤ Real.exp 128 := by
    rw [show (128:ℝ)=(128:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 128
  rw [angle,Grove.angle,Real.exp_neg,div_le_iff₀ (by positivity),← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have he := mul_le_mul hm' hp (by positivity) (by positivity)
  linarith only [he,Real.pi_lt_four]

theorem limit_fit (hm : m ∈ Icc 2 3) :
    ‖vector m 9 128+((approx m 9 128:ℂ)+Complex.I)‖ ≤ 1/2^114 := by
  have hv := List.all_eq_true.mp terminal m (show m ∈ [2,3] by
    obtain ⟨_,_⟩ := hm;simp;omega)
  simp only [stop,Bool.and_eq_true,decide_eq_true_eq] at hv
  have cast (a : ℤ) (ha : a.natAbs ≤ 32) : |(a:ℝ)| ≤ 32 := by
    exact_mod_cast (show |a| ≤ 32 by rw [← Int.natCast_natAbs];exact_mod_cast ha)
  have he := cast _ hv.1
  have hi := cast _ hv.2
  rw [unit] at hi
  push_cast at he hi
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show (128:ℝ) = knot (9+1) by norm_num [knot]]
  simp only [vector,approx,right,Stem.right,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,add_zero,zero_add]
  rw [← add_div,show (1:ℝ) = 2^120/2^120 by norm_num,← add_div,abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2^120)]
  linarith only [he,hi]

theorem initial (hx : x ∈ Ioc (0:ℝ) (1/2^126)) (hy : y ∈ Icc (0:ℝ) 2)
    (hv : ‖V+((y:ℂ)+Complex.I)‖ ≤ 1/2^114) :
    ‖1+(x:ℂ)*V-expo x y‖ ≤ x/2^113 := by
  have hc : ‖exponent x y‖ ≤ x*3 := by
    rw [exponent,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left (Bud.size_complex hy) hx.1.le
  have he := (Complex.norm_exp_sub_one_sub_id_le
    (hc.trans (by linarith only [hx.2]))).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2)
  rw [show 1+(x:ℂ)*V-expo x y =
    (x:ℂ)*(V+((y:ℂ)+Complex.I))-(Complex.exp (exponent x y)-1-exponent x y)
    by rw [expo,exponent];ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  linarith only [he,hx.1,mul_le_mul_of_nonneg_left hx.2 hx.1.le,
    mul_le_mul_of_nonneg_left hv hx.1.le]

theorem last (hm : m ∈ Icc 2 3) : ‖adjusted m 9 128‖ ≤ angle m 128/2^106 := by
  have ht := initial ⟨(Bud.extent hm (by decide) last_mem).1,tiny hm⟩
    (Bud.range hm (by decide) last_mem) (limit_fit hm)
  rw [adjust_eq,norm_mul,model]
  exact (mul_le_mul (factor_size hm (by decide) last_mem) ht (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)

end
end VortexM2.Petal
