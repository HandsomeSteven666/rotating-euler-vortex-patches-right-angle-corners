import VortexM2.ScalarCell

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable {R : Rows} {G : Grid d w} {T : Op}

theorem matrix_test (L : Vec →L[ℝ] Vec)
    (h : ∀ i, (∑ k : Idx, |L (Slice.unitVec k) i - C d i k|) ≤ rad d i)
    (a : Vec) : Encloses d (L a) a (rad d) ‖a‖ := by
  have hx : ∑ k : Idx, a k • Slice.unitVec k = a := by
    ext i
    simp [Finset.sum_apply,Slice.unitVec]
  have hl : L a = ∑ k : Idx, a k • L (Slice.unitVec k) := by
    conv_lhs => rw [← hx]
    simp only [map_sum,map_smul]
  intro i
  have he : L a i - mv (C d) a i =
      ∑ k, (L (Slice.unitVec k) i - C d i k) * a k := by
    rw [hl,Finset.sum_apply,mv,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply,smul_eq_mul,sub_mul,mul_comm (a k)]
  rw [he]
  exact (sum_bound_const _ a ‖a‖ (fun k => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a k)).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

/-- Once the signed scalar row has been identified, all three continuous
operator tests follow from scalar moments and two L¹ error bounds. -/
theorem Tests.rows (h : Tests G R) (hr : Valid R)
    (hv : ∀ f x, (T f).1 x = pair (R x) f) : Quadrature G T := by
  have he (f : WeightedBanach) : G.mesh.eval (T f) = samples G.mesh R f :=
    funext fun i => hv _ (G.mesh.point i)
  constructor
  · let L := (G.mesh.eval.comp T).comp G.mesh.J
    apply matrix_test L
    intro i
    have he' (k : Idx) : L (Slice.unitVec k) = samples G.mesh R (G.mesh.J (Slice.unitVec k)) :=
      he _
    simp_rw [he']
    exact h.entries i
  · intro f
    rw [he]
    exact h.density hr f
  intro f k hk x hx
  change |(T f).1 x - (G.mesh.J (G.mesh.eval (T f))).1 x| ≤ _
  rw [hv,he]
  exact h.local_error hr hk hx f

#print axioms Tests.rows

end
end VortexM2.Scalar
