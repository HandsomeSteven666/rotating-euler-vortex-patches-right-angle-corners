import VortexM2.ScalarSupport

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable (G : Grid d w)

def localProxy (i : Idx) (k : ℕ) (s : ℝ) :=
  sample (coeff G i) (k+1) * (width w k * piece G.mesh k false s) +
  sample (coeff G i) k * (width w k * piece G.mesh k true s)

theorem sparse (i : Idx) (hk : k < 128)
    (hx : hatCoord s ∈ Icc (G.mesh.knot k) (G.mesh.knot (k+1))) :
    proxy G i s = localProxy G i k s := by
  let a := coeff G i
  have hl (j : Idx) :
      a j * (width w j * piece G.mesh j false s) =
      (if j.val+1 = k+1 then a j else 0) * (width w k * piece G.mesh k false s) := by
    by_cases h : j.val = k
    · rw [if_pos (by omega : j.val+1 = k+1),h]
    rw [if_neg (by omega : j.val+1 ≠ k+1),off_cell hk hx h,mul_zero,mul_zero,zero_mul]
  have hr (j : Idx) :
      a j * (width w (j.val+1) * piece G.mesh (j.val+1) true s) =
      (if j.val+1 = k then a j else 0) * (width w k * piece G.mesh k true s) := by
    by_cases h : j.val+1 = k
    · rw [if_pos h,h]
    rw [if_neg h,off_cell hk hx h,mul_zero,mul_zero,zero_mul]
  have he (j : Idx) : C d i j * hats G j s =
      (if j.val+1 = k+1 then a j else 0) * (width w k * piece G.mesh k false s) +
      (if j.val+1 = k then a j else 0) * (width w k * piece G.mesh k true s) := by
    rw [← hl j,← hr j,← mul_add,hats,← mul_assoc]
    rfl
  unfold proxy
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,neighboring,neighboring]
  rfl

/-- The same two samples also suffice for each signed matrix moment. -/
theorem basis_on_cell (g : HatMesh) (j : Idx) (hk : k < 128)
    (hx : hatCoord s ∈ Icc (g.knot k) (g.knot (k+1))) :
    g.spline (Slice.unitVec j) (hatCoord s) =
      (1-g.ramp k (hatCoord s)) * (if j.val+1 = k then 1 else 0) +
      g.ramp k (hatCoord s) * (if j.val = k then 1 else 0) := by
  have he (n : ℕ) : sample (Slice.unitVec j) n = if j.val+1 = n then 1 else 0 := by
    cases n with
    | zero => simp [sample]
    | succ n =>
      by_cases hn : n < 128
      · simp [sample,hn,Slice.unitVec,Fin.ext_iff]
      have hh : j.val ≠ n := by omega
      simp [sample,hn,hh]
  rw [g.affine _ hk hx,he,he]
  simp

#print axioms sparse

end
end VortexM2.Scalar
