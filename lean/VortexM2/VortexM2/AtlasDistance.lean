import VortexM2.AtlasCos

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

variable {G : ℝ → ℝ} {M : ℝ}

theorem graph_pi (ht : test A = true) (hg : Frame (Hol.source A) G M)
    (hc : c ∈ Ioc 0 Real.pi) : G c ≤ Real.pi := by
  have hu := (control ht _ (zmem hc) (centerZ c) (by simp)).1
  rw [Disk.q_real,Complex.norm_real,Real.norm_eq_abs] at hu
  have hi : centerArg c ≤ 1 := sub_nonneg.mp (by rw [centerArg_comp_square];positivity)
  rw [centerArg,div_le_iff₀ Real.pi_pos] at hi
  rw [hg.graph c hc,Hol.source]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
    (base_bounds hc).1.le).trans (by linarith only [hi])

structure Level (c : ℝ) (Y : ℂ) : Prop where
  real : -c/6 ≤ Y.re
  imag : |Y.im| ≤ c/6
  size : ‖Y‖ ≤ 13/6*c
  top : ‖Y‖ ≤ 4

theorem level (ht : test A = true) (hg : Frame (Hol.source A) G M)
    (hz : Region c Z) : Level c (graph A Z) := by
  have he := graph_close ht hg hz
  have hr := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hr
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hc := (hg.cap _ hz.phase).1
  have hh := norm_add_le (graph A Z-G c) (G c:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at hh
  exact ⟨by linarith only [hr.1,hc],hi,by linarith only [hh,he,graph_bound ht hg hz.phase],
    by linarith only [hh,he,hz.phase.2,graph_pi ht hg hz.phase,Real.pi_lt_d2]⟩

theorem Level.scale (hy : Level c Y) (hξ : ξ ∈ Icc (0:ℝ) 1) : Level c (ξ*Y) := by
  have hp := mul_le_of_le_one_left (abs_nonneg Y.im) hξ.2
  have hq := mul_le_of_le_one_left (norm_nonneg Y) hξ.2
  constructor
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hc := (abs_nonneg _).trans hy.imag
    linarith only [mul_le_mul_of_nonneg_left hy.real hξ.1,mul_le_of_le_one_left hc hξ.2]
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_nonneg hξ.1]
    exact hp.trans hy.imag
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hξ.1]
    exact hq.trans hy.size
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hξ.1]
  exact hq.trans hy.top

theorem distance (hz : Region c Z) (hy : Level c Y) :
    c^2/8 ≤ (Complex.cosh Y - Complex.cos Z).re := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy.imag 2
  rw [sq_abs] at hs
  have hp : 0 ≤ 1-Y.im^2/2 := by
    linarith only [hs,pow_le_pow_left₀ hz.phase.1.le
      (hz.phase.2.trans Real.pi_lt_four.le) 2]
  have he := mul_le_mul (Real.one_le_cosh Y.re)
    (Real.one_sub_sq_div_two_le_cos (x:=Y.im)) hp (Real.cosh_pos _).le
  rw [Complex.sub_re,complex_cosh_re_formula]
  linarith only [he,hz.cos_bound,hs,sq_nonneg c]

end
end VortexM2.Atlas
