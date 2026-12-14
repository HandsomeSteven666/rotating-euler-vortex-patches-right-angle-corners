import VortexM2.FiniteCertOperator
import VortexM2.HatAverages

open Set
namespace VortexM2.FiniteCert
open HatMesh
noncomputable section

abbrev Op := WeightedBanach →L[ℝ] WeightedBanach
variable {d : Data} {w : Array ℤ} {b : Caps} {qs : List Nat}

def remainder (g : Grid d w) (T : Op) : Op :=
  (ContinuousLinearMap.id ℝ WeightedBanach - g.mesh.P).comp T

/-- Continuous estimates still needed from quadrature. Each comparison is
against the original matrix data or the actual affine interpolant. -/
structure Quadrature (g : Grid d w) (T : Op) : Prop where
  matrix : ∀ x : Vec, Encloses d (g.mesh.eval (T (g.mesh.J x))) x (rad d) ‖x‖
  density : ∀ f : WeightedBanach, Encloses d (g.mesh.eval (T f)) (avg g f) (delta d) ‖f‖
  cells : ∀ f : WeightedBanach, ∀ k < 128,
    OnCell g.mesh (remainder g T f) k (height d k * ‖f‖)

variable {g : Grid d w} {T : Op} {e s z l : ℝ}

theorem Quadrature.rem_le (q : Quadrature g T) (f : WeightedBanach) :
    ‖remainder g T f‖ ≤ 3/10 * ‖f‖ := by
  apply (ContinuousMap.norm_le (remainder g T f).1 (by positivity : (0:ℝ) ≤ 3/10 * ‖f‖)).mpr
  intro x
  obtain ⟨k,hk,hx⟩ := g.mesh.cover x
  rw [Real.norm_eq_abs]
  exact (q.cells f k hk x hx).trans (mul_le_mul_of_nonneg_right
    (g.height_le hk).2 (norm_nonneg _))

theorem Quadrature.defect (q : Quadrature g T) (h : Checked d b qs)
    (r : RealBounds d e s z l) (he : 0 ≤ e) :
    ‖ContinuousLinearMap.id ℝ Vec - (applyR d).comp
      (ContinuousLinearMap.id ℝ Vec + (g.mesh.eval.comp T).comp g.mesh.J)‖ ≤ e := by
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro a
  apply pi_le
  intro i
  exact (h.defect_le (q.matrix a) i).trans
    (mul_le_mul_of_nonneg_right (r.err i) (norm_nonneg _))

theorem Quadrature.mass (q : Quadrature g T) (h : Checked d b qs)
    (r : RealBounds d e s z l) (f : WeightedBanach) :
    ‖applyR d (g.mesh.eval (T f))‖ ≤ s * ‖f‖ := by
  apply pi_le
  intro i
  exact (h.mass_le (q.density f) (avg_norm g f) i).trans
    (mul_le_mul_of_nonneg_right (r.mass i) (norm_nonneg _))

theorem Quadrature.moment (q : Quadrature g T) (h : Checked d b qs)
    (f : WeightedBanach) (i : Idx) :
    |applyR d (g.mesh.eval (T (remainder g T f))) i| ≤ rowMoment d i * ‖f‖ := by
  apply h.moment_le _ (avg_weighted g (norm_nonneg f) (q.cells f))
  intro j
  obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := g.at_cell j.isLt
  have hn : 0 ≤ delta d j := div_nonneg (by exact_mod_cast hd) (by norm_num)
  exact (q.density (remainder g T f) j).trans (mul_le_mul_of_nonneg_left (q.rem_le f) hn)

theorem Quadrature.moment_norm (q : Quadrature g T) (h : Checked d b qs)
    (r : RealBounds d e s z l) (f : WeightedBanach) :
    ‖applyR d (g.mesh.eval (T (remainder g T f)))‖ ≤ z * ‖f‖ := by
  apply pi_le
  intro i
  exact (q.moment h f i).trans (mul_le_mul_of_nonneg_right (r.mom i) (norm_nonneg _))

/-- Charge the larger of the two adjacent moments only on its own cell. -/
theorem Quadrature.local_error (q : Quadrature g T) (h : Checked d b qs)
    (r : RealBounds d e s z l) (hl : 3/10 ≤ l) (f : WeightedBanach) :
    ‖remainder g T f - g.mesh.J (applyR d (g.mesh.eval (T (remainder g T f))))‖ ≤ l * ‖f‖ := by
  let a := applyR d (g.mesh.eval (T (remainder g T f)))
  have hn := norm_nonneg f
  have hl0 : 0 ≤ l := by linarith
  apply (ContinuousMap.norm_le (remainder g T f - g.mesh.J a).1 (mul_nonneg hl0 hn)).mpr
  intro x
  obtain ⟨k,hk,hx⟩ := g.mesh.cover x
  have ha : ∀ j : Idx, |a j| ≤ rowMoment d j * ‖f‖ := q.moment h f
  have hleft : |sample a k| ≤ (l - height d k) * ‖f‖ := by
    cases k with
    | zero =>
      rw [sample,abs_zero]
      exact mul_nonneg (sub_nonneg.mpr ((g.height_le hk).2.trans hl)) hn
    | succ k =>
      let j : Idx := ⟨k,by omega⟩
      rw [sample,dif_pos j.isLt]
      exact (ha j).trans (mul_le_mul_of_nonneg_right
        (le_sub_iff_add_le'.mpr (r.right j)) hn)
  have hright : |sample a (k+1)| ≤ (l - height d k) * ‖f‖ := by
    rw [sample,dif_pos hk]
    exact (ha ⟨k,hk⟩).trans (mul_le_mul_of_nonneg_right
      (le_sub_iff_add_le'.mpr (r.left ⟨k,hk⟩)) hn)
  change ‖(remainder g T f).1 x - g.mesh.spline a (hatCoord x)‖ ≤ _
  rw [Real.norm_eq_abs, g.mesh.affine a hk hx]
  exact (abs_sub _ _).trans ((add_le_add (q.cells f k hk x hx)
    (affine_bound (g.mesh.ramp_range _ _) hleft hright)).trans_eq (by ring))

#print axioms Quadrature.defect
#print axioms Quadrature.local_error
end
end VortexM2.FiniteCert
