import VortexM2.LensRoots

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog

theorem contract {U V R C : ℂ}
    (hs : 0 < d) (hd : d ≤ 1/2^24)
    (hr : ‖R-1‖ ≤ 1024*d) (hc : ‖C-V‖ ≤ 1024*d) (hv : ‖V‖ = 1)
    (hu : ‖U‖ ≤ 1) (h1 : ‖1-U‖ ≤ 6*d)
    (hb : ‖Z‖ ≤ 640) (hh : V=1 ∨ ‖Z‖ ≤ 4096*d) :
    ‖(R^2-(U*C)^2)*Z-(1-U)*C*(R+C)‖ ≤ 2^23*d := by
  have near (X Y : ℂ) (hx : ‖X-Y‖ ≤ 1024*d) (hy : ‖Y‖ = 1) : ‖X‖ ≤ 2 := by
    have he := norm_sub_le_norm_sub_add_norm_sub X Y 0
    rw [sub_zero,sub_zero,hy] at he
    linarith only [he,hx,hd]
  have hR := near R 1 hr norm_one
  have hC := near C V hc hv
  have hU : ‖U*C‖ ≤ 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hC
  have he : ‖(1-U)*C‖ ≤ 12*d := by
    rw [norm_mul]
    exact (mul_le_mul h1 hC (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ha : ‖(1-U)*C*(R+C)‖ ≤ 48*d := by
    rw [norm_mul]
    exact (mul_le_mul he ((norm_add_le _ _).trans (add_le_add hR hC)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hz : ‖(R^2-(U*C)^2)*Z‖ ≤ 2^22*3/2*d := by
    rw [norm_mul]
    rcases hh with h|h
    · rw [h] at hc
      have hx : ‖R-U*C‖ ≤ 2060*d := by
        rw [show R-U*C = R-1-(C-1)+(1-U)*C by ring]
        refine (norm_add_le _ _).trans ?_
        exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hr hc)) he).trans_eq (by ring)
      rw [sq_sub_sq,norm_mul,mul_comm ‖R+U*C‖]
      refine (mul_le_mul (mul_le_mul hx ((norm_add_le _ _).trans (add_le_add hR hU))
        (norm_nonneg _) (by positivity)) hb (norm_nonneg _) (by positivity)).trans ?_
      linarith only [hs]
    refine (mul_le_mul (norm_sub_le _ _) h (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_pow,norm_pow]
    refine (mul_le_mul_of_nonneg_right (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hR 2)
      (pow_le_pow_left₀ (norm_nonneg _) hU 2)) (by positivity : 0 ≤ 4096*d)).trans ?_
    linarith only [hs]
  exact (norm_sub_le _ _).trans ((add_le_add hz ha).trans (by linarith only [hs]))

end
end VortexM2.Lens
