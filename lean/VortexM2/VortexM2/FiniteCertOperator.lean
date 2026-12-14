import VortexM2.CertifiedMesh
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

namespace VortexM2.FiniteCert
open HatMesh
noncomputable section

def mv (A : Idx → Idx → ℝ) (x : Vec) (i : Idx) : ℝ := ∑ j, A i j * x j

def applyR (d : Data) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := mv (R d)
      map_add' := by intro x y; ext i; simp [mv,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        simp only [mv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

theorem sum_bound (a x b : Idx → ℝ) (m : ℝ) (hx : ∀ j, |x j| ≤ b j * m) :
    |∑ j, a j * x j| ≤ (∑ j, |a j| * b j) * m := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

theorem sum_bound_const (a x : Idx → ℝ) (m : ℝ) (hx : ∀ j, |x j| ≤ m) :
    |∑ j, a j * x j| ≤ (∑ j, |a j|) * m := by
  simpa only [mul_one] using sum_bound a x (fun _ => 1) m (by simpa only [one_mul])

theorem pi_le (x : Vec) {B : ℝ} (h : ∀ i, |x i| ≤ B) : ‖x‖ ≤ B := by
  have h0 := (abs_nonneg _).trans (h 0)
  exact (pi_norm_le_iff_of_nonneg h0).mpr fun i => by rw [Real.norm_eq_abs]; exact h i

variable {d : Data} {b : Caps} {qs : List Nat}

theorem Checked.mul_C (h : Checked d b qs) (a : Vec) (i : Idx) :
    applyR d (mv (C d) a) i = mv (RC d) a i := by
  change (∑ j, R d i j * ∑ k, C d j k * a k) = ∑ k, RC d i k * a k
  simp_rw [h.RC_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem Checked.mul_Q (h : Checked d b qs) (a : Vec) (i : Idx) :
    applyR d (a + mv (C d) a) i = mv (RQ d) a i := by
  rw [map_add,Pi.add_apply,h.mul_C]
  change mv (R d) a i + _ = _
  simp [mv,RC_eq,sub_mul,Finset.sum_sub_distrib]

/-- The columnwise analytic estimates enter only before multiplication by R. -/
def Encloses (d : Data) (y a : Vec) (v : Idx → ℝ) (m : ℝ) : Prop :=
  ∀ j, |y j - mv (C d) a j| ≤ v j * m

theorem Checked.perturb (h : Checked d b qs) {y a : Vec} {v : Idx → ℝ} {m : ℝ}
    (hr : Encloses d y a v m) (i : Idx) :
    |applyR d y i - mv (RC d) a i| ≤ (∑ j, |R d i j| * v j) * m := by
  rw [← h.mul_C, ← Pi.sub_apply, ← map_sub]
  exact sum_bound (R d i) (y - mv (C d) a) v m hr

theorem Checked.mass_le (h : Checked d b qs) {y a : Vec} {m : ℝ}
    (hr : Encloses d y a (delta d) m) (ha : ∀ k, |a k| ≤ m) (i : Idx) :
    |applyR d y i| ≤ rowMass d i * m := by
  rw [rowMass,add_mul]
  have ht := add_le_add (sum_bound_const (RC d i) a m ha) (h.perturb hr i)
  have hh := (abs_add_le (mv (RC d) a i) (applyR d y i - mv (RC d) a i)).trans ht
  rwa [add_sub_cancel] at hh

theorem Checked.moment_le (h : Checked d b qs) {y a : Vec} {m : ℝ}
    (hr : Encloses d y a (delta d) (3/10*m))
    (ha : ∀ k, |a k| ≤ weight d k * m) (i : Idx) :
    |applyR d y i| ≤ rowMoment d i * m := by
  rw [rowMoment,add_mul,mul_assoc, mul_left_comm (3/10 : ℝ)]
  have ht := add_le_add (sum_bound (RC d i) a (weight d) m ha) (h.perturb hr i)
  have hh := (abs_add_le (mv (RC d) a i) (applyR d y i - mv (RC d) a i)).trans ht
  rwa [add_sub_cancel] at hh

theorem Checked.defect_le (h : Checked d b qs) {y a : Vec}
    (hr : Encloses d y a (rad d) ‖a‖) (i : Idx) :
    |a i - applyR d (a + y) i| ≤ rowError d i * ‖a‖ := by
  have hd : a i - mv (RQ d) a i =
      ∑ k : Idx, ((if k = i then 1 else 0) - RQ d i k) * a k := by
    simp [mv,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have hmid : |a i - mv (RQ d) a i| ≤
      (∑ k : Idx, |(if k = i then 1 else 0) - RQ d i k|) * ‖a‖ := by
    rw [hd]
    exact sum_bound_const _ a _ (fun k => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a k)
  have he : a i - applyR d (a+y) i = (a i - mv (RQ d) a i) -
      (applyR d y i - mv (RC d) a i) := by
    rw [← h.mul_Q, map_add, map_add, Pi.add_apply, Pi.add_apply, h.mul_C]
    ring
  rw [he,rowError,add_mul]
  exact (abs_sub _ _).trans (add_le_add hmid (h.perturb hr i))

#print axioms Checked.defect_le
#print axioms Checked.mass_le
#print axioms Checked.moment_le
end
end VortexM2.FiniteCert
