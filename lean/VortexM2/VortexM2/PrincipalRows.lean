import VortexM2.ContinuousRows
import VortexM2.PrincipalCheck

namespace VortexM2.FiniteCert
open Packed HatMesh
noncomputable section

private theorem projection_entry {qs : List ℕ} {d : Data} {b : Caps} (h : Checked d b qs)
    (i k : Idx) :
    Int.ofNat (lane (qs.getD i 0) k) - Int.ofNat bias = qZ d i k := by
  have hc := entry h.cols k.val k.isLt
  simp only [columnOK,decide_eq_true_eq] at hc
  have hi : i.val < qs.length := by rw [h.len]; exact i.isLt
  have ht := congrArg (fun a : List Int => a.getD i.val 0) hc.symm
  simpa [col,project,qZ,hi] using ht

private theorem packedC_eq {qs : List ℕ} {d : Data} {b : Caps} (h : Checked d b qs)
    (i k : Idx) :
    (absZ (packedC (qs.getD i 0) i k) : ℝ) = 10^12 * |C d i k| := by
  have hz (x : ℤ) : (absZ x : ℝ) = |(x : ℝ)| := by
    unfold absZ
    split
    · next h => rw [Int.cast_neg, abs_of_neg (by exact_mod_cast h)]
    · next h => rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]
  rw [hz,packedC,projection_entry h,← abs_of_pos (show (0:ℝ)<10^12 by norm_num),
    ← abs_mul,Int.cast_sub,C,Q]
  apply congrArg abs
  simp only [← Fin.ext_iff]
  split <;> push_cast <;> ring

theorem principal_le {qs : List ℕ} {d : Data} {b : Caps} (h : Checked d b qs)
    (hc : first (principalOK qs d) 128 = true) (i : Idx) :
    (∑ k, |C d i k|) + delta d i ≤ 27/10 := by
  have hp := entry hc i.val i.isLt
  simp only [principalOK,decide_eq_true_eq,sumMap] at hp
  have hsum (f : ℕ → ℤ) :
      ((∑ k ∈ Finset.range 128, f k : ℤ) : ℝ) = ∑ k : Idx, (f k.val : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range f, Int.cast_sum]
  have ht := (Int.cast_le (R := ℝ)).mpr hp
  rw [Int.cast_add,Int.cast_mul,hsum] at ht
  simp_rw [packedC_eq h i,← Finset.mul_sum] at ht
  norm_num [delta] at ht ⊢
  linarith only [ht]

theorem Quadrature.source_norm {g : Grid M2.d M2.widths} {T : Op} (q : Quadrature g T) :
    ‖T‖ ≤ 3 := by
  apply T.opNorm_le_bound (by norm_num)
  intro f
  have hrow : ‖g.mesh.eval (T f)‖ ≤ 27/10*‖f‖ := by
    apply pi_le
    intro i
    have hh := q.density f i
    have ht : |mv (C M2.d) (avg g f) i| ≤ (∑ k, |C M2.d i k|) * ‖f‖ :=
      sum_bound_const _ _ _ (avg_norm g f)
    have hr := mul_le_mul_of_nonneg_right (principal_le M2.checked M2.baseChecked i) (norm_nonneg f)
    rw [add_mul] at hr
    have ha := (abs_add_le _ _).trans (add_le_add ht hh)
    rw [add_sub_cancel] at ha
    exact ha.trans hr
  have hproj : ‖g.mesh.P (T f)‖ ≤ 27/10*‖f‖ :=
    (g.mesh.function_bound (g.mesh.eval (T f))).trans hrow
  have hl : ‖T f - g.mesh.P (T f)‖ ≤ 3/10*‖f‖ := q.rem_le f
  have ht := (norm_add_le _ _).trans (add_le_add hl hproj)
  rw [sub_add_cancel] at ht
  exact ht.trans_eq (by ring)

#print axioms principal_le
#print axioms Quadrature.source_norm
end
end VortexM2.FiniteCert
