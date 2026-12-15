import VortexM2.NearQuadProfile

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def plane (U P Q : ℂ) :=
  2*anti U (U*Q) - (anti (U-1) (U*Q-P) - anti (U-1) (-P)) -
    (anti (U+1) (U*Q-P) - anti (U+1) (-P)) - P*(2*term 1 Q)

theorem plane_real (u p q : ℝ) : plane u p q = (Primitive.plane p u q:ℂ) := by
  rw [← Hol.plane_real]
  unfold plane Hol.plane Hol.anti Hol.term
  push_cast
  rfl

theorem plane_holo {k : ℂ → ℂ} (hf : AnalyticAt ℂ f T) (hg : AnalyticAt ℂ g T)
    (hk : AnalyticAt ℂ k T) (h : Inputs (f T) (g T) (k T)) :
    AnalyticAt ℂ (fun z => plane (f z) (g z) (k z)) T := by
  have hm : AnalyticAt ℂ (fun z => f z - 1) T := hf.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun z => f z + 1) T := hf.add analyticAt_const
  have ht : AnalyticAt ℂ (fun z => f z*k z - g z) T := (hf.mul hk).sub hg
  have ha : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) T := analyticAt_const
  exact (((analyticAt_const.mul (anti_holo hf (hf.mul hk) h.center)).sub
      ((anti_holo hm ht h.minus).sub (anti_holo hm hg.neg h.left))).sub
      ((anti_holo hp ht h.plus).sub (anti_holo hp hg.neg h.right))).sub
    (hg.mul (analyticAt_const.mul (term_holo ha hk h.last)))

theorem plane_le (h : Inputs U P Q) : ‖plane U P Q‖ ≤ 15000 := by
  have he : ‖P*(2*term 1 Q)‖ ≤ 400 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul h.target (mul_le_mul_of_nonneg_left (term_le h.last) two_pos.le)
      (by positivity) (by norm_num)).trans (by norm_num)
  have hc : ‖2*anti U (U*Q)‖ ≤ 4560 := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [anti_le h.center]
  unfold plane
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hc
      ((norm_sub_le _ _).trans (add_le_add (anti_le h.minus) (anti_le h.left)))))
      ((norm_sub_le _ _).trans (add_le_add (anti_le h.plus) (anti_le h.right))))) he).trans ?_)
  norm_num

end
end VortexM2.NearQuad
