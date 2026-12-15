import VortexM2.NearQuadModulus

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def term (V X : ℂ) := Complex.log (V^2+X^2)
def anti (V X : ℂ) := X*term V X-2*X + 2*V*Complex.arctan (X/V)

theorem term_holo (hf : AnalyticAt ℂ f T) (hg : AnalyticAt ℂ g T)
    (h : Fit (f T) (g T)) : AnalyticAt ℂ (fun z => term (f z) (g z)) T := by
  have hs : f T^2+g T^2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff,Complex.add_re]
    exact Or.inl (add_pos_of_pos_of_nonneg h.positive h.height.pos)
  exact (analyticAt_clog hs).comp (f:=fun z => f z^2+g z^2) ((hf.pow 2).add (hg.pow 2))

theorem term_le (h : Fit V X) : ‖term V X‖ ≤ 100 := by
  have hl : (2:ℝ)⁻¹ ^ 101 ≤ ‖V^2+X^2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    have he := h.lo
    norm_num [Window.gap] at he ⊢
    linarith only [he,h.height.pos]
  have hh : ‖V^2+X^2‖ ≤ (2:ℝ)^10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h.hi 2)
      (pow_le_pow_left₀ (norm_nonneg _) h.size 2)).trans (by norm_num)
  have hg := Real.log_le_log (by positivity) hl
  have hu := Real.log_le_log ((by positivity : (0:ℝ) < 2⁻¹ ^ 101).trans_le hl) hh
  rw [Real.log_pow,Real.log_inv] at hg
  rw [Real.log_pow] at hu
  push_cast at hg hu
  exact (Hol.log_bound _ (b:=96) (by
    rw [abs_le];constructor <;> linarith only [hg,hu,Real.log_two_lt_d9])).trans (by norm_num)

theorem anti_holo (hf : AnalyticAt ℂ f T) (hg : AnalyticAt ℂ g T)
    (h : Fit (f T) (g T)) : AnalyticAt ℂ (fun z => anti (f z) (g z)) T := by
  have ht := (atan_holo h).comp (f:=fun z => g z/f z) (hg.div hf h.ne)
  exact ((hg.mul (term_holo hf hg h)).sub (analyticAt_const.mul hg)).add
    ((analyticAt_const.mul hf).mul ht)

theorem anti_le (h : Fit V X) : ‖anti V X‖ ≤ 2280 := by
  unfold anti
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul h.size (term_le h) (norm_nonneg _) (by norm_num),h.size,
    mul_le_mul h.hi (atan_le h.ratio) (norm_nonneg _) (by norm_num)]

end
end VortexM2.NearQuad
