import VortexM2.AtlasGraph
import VortexM2.LongArcQuartic

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem real_cos (hc : c ∈ Ioc 0 Real.pi) (hx : |x-c| ≤ c/16) :
    Real.cos x ≤ 1-7/40*c^2 := by
  have ha : 0 ≤ 15/16*c := mul_nonneg (by norm_num) hc.1.le
  have hb : 15/16*c ≤ Real.pi := by linarith only [hc.1,hc.2]
  have hv : Real.cos x ≤ Real.cos (15/16*c) := by
    rw [abs_le] at hx
    by_cases hp : x ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨ha,hb⟩
        ⟨by linarith only [hx.1,hc.1],hp⟩ (by linarith only [hx.1])
    rw [← Real.cos_two_pi_sub x]
    exact Real.strictAntiOn_cos.antitoneOn ⟨ha,hb⟩
      ⟨by linarith only [hx.2,hc.2,hc.1],by linarith only [hp]⟩
      (by linarith only [hx.2,hc.2])
  have hq : (1/5 : ℝ) ≤ 2 / Real.pi^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  have hf := Real.cos_le_one_sub_mul_cos_sq (show |15/16*c| ≤ Real.pi by
    rw [abs_of_nonneg ha];exact hb)
  linarith only [hv,hf,mul_le_mul_of_nonneg_right hq (sq_nonneg (15/16*c)),sq_nonneg c]

theorem cosh_upper (hy : |y| ≤ 1) : Real.cosh y ≤ 1+y^2 := by
  have he := LongArc.cosh_upper (y:=|y|) ⟨abs_nonneg _,hy.trans (by norm_num)⟩
  rw [Real.cosh_abs,sq_abs,show |y|^4 = y^2*y^2 by rw [show 4=2+2 by decide,pow_add,sq_abs]] at he
  have hb := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,one_pow] at hb
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg y),sq_nonneg y]

theorem Region.cos_bound (h : Region c Z) : (Complex.cos Z).re ≤ 1-7/40*c^2+(c/16)^2 := by
  have hr := (Complex.abs_re_le_norm _).trans h.close
  have hi := (Complex.abs_im_le_norm _).trans h.close
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hg := cosh_upper (hi.trans (by linarith only [h.phase.2,Real.pi_lt_four]))
  have hv := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hv
  rw [complex_cos_re_formula]
  have he := mul_le_mul_of_nonneg_right (Real.cos_le_one Z.re)
    (sub_nonneg.mpr (Real.one_le_cosh Z.im))
  linarith only [he,hg,hv,real_cos h.phase hr]

end
end VortexM2.Atlas
