import VortexM2.GramCompose

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

open Low

theorem root {m : ℕ} {c : List ℚ} {a Y q k : ℝ} (hm : 2 ≤ m) (hc : Small c)
    (e : Estimates m c a Y C) (hY : 0 ≤ Y) (hn : 0 ≤ loss m Y C)
    (hin : Function.Injective A) (hA : ‖A‖ ≤ k)
    (hd : ‖identity - A.comp (J hm hc)‖ ≤ Z)
    (hq : q ∈ Ico 0 1) (hstep : Z + k*loss m Y C ≤ q)
    (hb : k*Y + q*radius34 ≤ radius34) :
    ∃ x ∈ region, Low.F hm hc x = 0 := by
  have hk := (norm_nonneg A).trans hA
  have hr : ‖Low.F hm hc 0‖ ≤ Y := by
    apply (ContinuousMap.norm_le (Low.F hm hc 0).1 hY).mpr
    intro d
    rw [evalF hm hc Low.mem,Real.norm_eq_abs]
    exact e.residual d
  let g (x : E) := x - A (Low.F hm hc x)
  have hf : dist (g 0) 0 ≤ k*Y := by
    unfold g
    rw [dist_zero_right,zero_sub,norm_neg]
    exact (A.le_opNorm _).trans (mul_le_mul hA hr (norm_nonneg _) hk)
  have hl (x : E) (hx : x ∈ region) (z : E) (hz : z ∈ region) :
      dist (g x) (g z) ≤ q * dist x z := by
    let L := identity - A.comp (J hm hc)
    let R := Low.F hm hc x - Low.F hm hc z - J hm hc (x-z)
    have he : g x - g z = L (x-z) - A R := by
      change x - A (Low.F hm hc x) - (z - A (Low.F hm hc z)) =
        x-z-A (J hm hc (x-z)) - A (Low.F hm hc x - Low.F hm hc z - J hm hc (x-z))
      simp only [map_sub]
      abel
    rw [dist_eq_norm,dist_eq_norm,he]
    have hL := (L.le_opNorm (x-z)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    have hR := (A.le_opNorm R).trans (mul_le_mul hA (Low.secant hm hc e hn hz hx) (norm_nonneg _) hk)
    refine (norm_sub_le _ _).trans ((add_le_add hL hR).trans ?_)
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  obtain ⟨x,⟨hx,he⟩,_⟩ := existsUnique_closedBall_fixedPoint g 0 radius34 (k*Y) q
    (by norm_num [radius34]) hq.1 hq.2 hf hl hb
  exact ⟨x,hx,hin ((sub_eq_self.mp he).trans (map_zero A).symm)⟩

#print axioms root

end
end VortexM2.Gram
