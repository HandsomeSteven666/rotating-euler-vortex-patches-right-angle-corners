import VortexM2.Center34Slope

/-! Single-center certification by the scalar mean value inequality. This needs
a uniform row error against the center only. There is no extra hypothesis that
the operator-valued derivative is continuous in norm. -/
open Set
namespace VortexM2.Low
open Sector FiniteCert
noncomputable section

variable {m : ℕ} {c : List ℚ} {a S Z Y C Γ q slack : ℝ}

def D (hm : 2 ≤ m) (hc : Small c) : Op :=
  weightedMultiply ⟨fun d => -diag m (graph c 0) d,
    (diag_cont hm (profile hc mem) (tight hc mem)).restrict.neg⟩

def invD (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (e : Estimates m c a Y C) : Op :=
  weightedMultiply ⟨fun d => (-diag m (graph c 0) d)⁻¹,
    ((diag_cont hm (profile hc mem) (tight hc mem)).restrict.neg).inv₀
      (fun d => neg_ne_zero.mpr (abs_pos.mp (ha.trans_le (e.lower d))))⟩

def integralOp (hm : 2 ≤ m) (hc : Small c) : Op :=
  sourceOp hm (profile hc mem) (tight hc mem)

def T (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (e : Estimates m c a Y C) : Op :=
  (invD hm hc ha e).comp (integralOp hm hc)

def J (hm : 2 ≤ m) (hc : Small c) : Op := D hm hc + integralOp hm hc

theorem jeval (hm : 2 ≤ m) (hc : Small c) (v : E) (d : PhaseInterval) :
    (J hm hc v).1 d = principal m c v d := by
  change -diag m (graph c 0) d * v.1 d + row m (graph c 0) (sourceDirection v) d = _
  unfold principal
  ring

theorem diagonal (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (e : Estimates m c a Y C) :
    (invD hm hc ha e).comp (D hm hc) = ContinuousLinearMap.id ℝ E ∧
    (D hm hc).comp (invD hm hc ha e) = ContinuousLinearMap.id ℝ E ∧
    ‖invD hm hc ha e‖ ≤ 1/a := by
  have hn (d : PhaseInterval) : -diag m (graph c 0) d ≠ 0 :=
    neg_ne_zero.mpr (abs_pos.mp (ha.trans_le (e.lower d)))
  refine ⟨?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    ext d
    exact inv_mul_cancel_left₀ (hn d) (v.1 d)
  · apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    ext d
    exact mul_inv_cancel_left₀ (hn d) (v.1 d)
  · unfold invD
    refine (weightedMultiply_norm _).trans ((ContinuousMap.norm_le _ (by positivity)).mpr ?_)
    intro d
    change ‖(-diag m (graph c 0) d)⁻¹‖ ≤ 1/a
    rw [norm_inv,norm_neg,Real.norm_eq_abs,one_div]
    exact (inv_le_inv₀ (ha.trans_le (e.lower d)) ha).mpr (e.lower d)

theorem secant (hm : 2 ≤ m) (hc : Small c) (e : Estimates m c a Y C)
    (hn : 0 ≤ loss m Y C) {x z : E} (hx : x ∈ region) (hz : z ∈ region) :
    ‖F hm hc z - F hm hc x - J hm hc (z-x)‖ ≤ loss m Y C * ‖z-x‖ := by
  change ‖(F hm hc z - F hm hc x - J hm hc (z-x)).1‖ ≤ _
  apply (ContinuousMap.norm_le _ (mul_nonneg hn (norm_nonneg _))).mpr
  intro d
  let v := z-x
  let p (t : ℝ) := x+t • v
  let R (t : ℝ) := (F hm hc (p t)).1 d - t * (J hm hc v).1 d
  let R' (t : ℝ) := slopeF m (graph c (p t)) v d - (J hm hc v).1 d
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt R (R' t) (Icc 0 1) t := by
    have hl := ((hasDerivAt_id' t).mul_const ((J hm hc v).1 d)).hasDerivWithinAt (s := Icc 0 1)
    rw [one_mul] at hl
    exact (line hm hc hx hz d ht).sub hl
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : ‖R' t‖ ≤ loss m Y C * ‖v‖ := by
    unfold R'
    rw [jeval,Real.norm_eq_abs]
    exact e.variation _ (segment hx hz ht) v d
  have hi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh hb (convex_Icc 0 1)
    (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  have h0 : R 0 = (F hm hc x).1 d := by simp [R,p]
  have h1 : R 1 = (F hm hc z).1 d - (J hm hc v).1 d := by simp [R,p,v]
  rw [h1,h0,sub_right_comm,sub_zero,norm_one,mul_one] at hi
  exact hi

set_option maxHeartbeats 500000 in
theorem uniqueness (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (hY : 0 ≤ Y)
    (hq : 0 ≤ q) (e : Estimates m c a Y C) (hn : 0 ≤ loss m Y C)
    (b : SingleBudget a S Z Y (2/m) C Γ q slack)
    {P V : Op} (hV : InverseBounds P (T hm hc ha e) V S Z) :
    ∃! x : E, x ∈ region ∧ F hm hc x = 0 := by
  obtain ⟨hDl,hDr,hd⟩ := diagonal hm hc ha e
  obtain ⟨hVl,hVr,hS,hZ⟩ := hV
  obtain ⟨hΓ,hq',hq1,_,hball,_⟩ := b
  have hS0 := (norm_nonneg V).trans hS
  have hg := (div_nonneg hS0 ha.le).trans hΓ
  let A := V.comp (invD hm hc ha e)
  have hA : ‖A‖ ≤ Γ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hS hd (norm_nonneg (invD hm hc ha e)) hS0).trans ?_)
    simpa only [div_eq_mul_inv,one_mul] using hΓ
  have hin : Function.Injective A := woodbury_preconditioner_injective _ _ _ _ hDr hVr
  have hfact : (D hm hc).comp (ContinuousLinearMap.id ℝ E + T hm hc ha e) = J hm hc := by
    apply ContinuousLinearMap.ext
    intro v
    change D hm hc (v + invD hm hc ha e (integralOp hm hc v)) = D hm hc v + integralOp hm hc v
    rw [map_add]
    exact congrArg (D hm hc v + ·) (DFunLike.congr_fun hDr (integralOp hm hc v))
  have hdef : ‖ContinuousLinearMap.id ℝ E - A.comp (J hm hc)‖ ≤ Z := by
    have hi := woodbury_defect_identity _ _ _ _ _ (0:Op) hDl hVl
    dsimp only at hi
    rw [sub_zero,hfact,ContinuousLinearMap.comp_zero,add_zero] at hi
    unfold A
    rw [hi]
    exact (norm_neg (V.comp ((ContinuousLinearMap.id ℝ E - P).comp (T hm hc ha e)))).le.trans hZ
  have hr : ‖F hm hc 0‖ ≤ Y := by
    change ‖(F hm hc 0).1‖ ≤ _
    exact (ContinuousMap.norm_le _ hY).mpr (fun d => by
      rw [evalF hm hc mem,Real.norm_eq_abs]; exact e.residual d)
  let f (x : E) := x - A (F hm hc x)
  have hf : dist (f 0) 0 ≤ Γ*Y := by
    unfold f
    rw [dist_zero_right,zero_sub,norm_neg]
    exact (A.le_opNorm _).trans (mul_le_mul hA hr (norm_nonneg _) hg)
  have hl (x : E) (hx : x ∈ region) (z : E) (hz : z ∈ region) :
      dist (f x) (f z) ≤ q * dist x z := by
    let L := ContinuousLinearMap.id ℝ E - A.comp (J hm hc)
    let R := F hm hc x - F hm hc z - J hm hc (x-z)
    have he : f x - f z = L (x-z) - A R := by
      change x - A (F hm hc x) - (z - A (F hm hc z)) =
        x-z-A (J hm hc (x-z)) - A (F hm hc x - F hm hc z - J hm hc (x-z))
      simp only [map_sub]
      abel
    rw [dist_eq_norm,dist_eq_norm,he]
    have hL := (L.le_opNorm (x-z)).trans (mul_le_mul_of_nonneg_right hdef (norm_nonneg _))
    have hR := (A.le_opNorm R).trans (mul_le_mul hA (secant hm hc e hn hz hx) (norm_nonneg _) hg)
    refine (norm_sub_le _ _).trans ((add_le_add hL hR).trans ?_)
    have hh : Z + Γ*loss m Y C ≤ q := by unfold loss; linarith
    linear_combination mul_le_mul_of_nonneg_right hh (norm_nonneg (x-z))
  obtain ⟨x,⟨hx,he⟩,hu⟩ := existsUnique_closedBall_fixedPoint f 0 radius34 (Γ*Y) q
    (by norm_num [radius34]) hq hq1 hf hl hball
  refine ⟨x,⟨hx,hin ((sub_eq_self.mp he).trans (map_zero A).symm)⟩,?_⟩
  rintro z ⟨hz,he'⟩
  exact hu z ⟨hz,by simp [f,he']⟩

#print axioms uniqueness
end
end VortexM2.Low
