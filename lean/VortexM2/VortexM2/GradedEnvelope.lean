import VortexM2.GradedRule

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

/-- A degree-63 polynomial bounds the quadrature error with no singularity
assumption at x=0. Its coefficients need not be stored in the quadrature data. -/
def Envelope (G : ℝ → ℝ) (a h e : ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree < 64 ∧
    ∀ x ∈ Icc (0:ℝ) 1, |G (h*x+a)-p.eval x| ≤ e

theorem Envelope.error (hh : 0 < h) (hi : IntervalIntegrable G volume a (a+h))
    (he : Envelope G a h e) :
    |(∫ s in a..a+h, G s)-Moments.value G a h| ≤ h*(2*e) := by
  obtain ⟨p,hp,hv⟩ := he
  have hf : IntervalIntegrable (fun x => G (h*x+a)) volume 0 1 := by
    simpa only [sub_self,zero_div,add_sub_cancel_left,div_self hh.ne'] using
      (hi.comp_add_right a).comp_mul_left h
  have ht := quadrature_positive_truncation_error (J:=Finset.univ) (p:=p.eval)
    (by norm_num : (0:ℝ) ≤ 1) hf ((quad_poly_continuous p).intervalIntegrable _ _)
    (fun i _ => gauss32Weight_nonnegative i)
    (fun i _ => Ioo_subset_Icc_self (gauss32Node_interior i))
    (by simpa only [sub_zero] using gauss32Weight_mass) (gauss32_exact_polynomial hp) hv
  rw [sub_zero,one_mul] at ht
  have hg := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) G h a
  rw [smul_eq_mul,mul_zero,zero_add,mul_one,add_comm h a] at hg
  have hx (i : Fin 32) : Moments.arg a h (1+gauss32Node i) = h*gauss32Node i+a := by
    unfold Moments.arg
    ring
  rw [← hg,Moments.value,FarQuad.rule,← mul_sub,abs_mul,abs_of_pos hh]
  simp only [hx]
  exact mul_le_mul_of_nonneg_left ht hh.le

def Verified (G : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ i < mesh.count, Envelope G (mesh.edge i) (mesh.width i) e

theorem Verified.bound (hi : IntervalIntegrable G volume 0 1) (he : Verified G e) :
    mesh.LocalBound G (2*e) := by
  intro i hx hh
  rw [← mesh.last i]
  refine Envelope.error hh ?_ (he i hx)
  rw [mesh.last]
  apply hi.mono_set
  rw [uIcc_of_le (mesh.order (Nat.le_succ _)),uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (mesh.left i) (mesh.right hx)

theorem quadrature (hm : 2 ≤ m) (hf : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (he : Verified (density m F d) e) : |short m F d - value m F d| ≤ 2*e :=
  price hm hf hd (he.bound (identity hm hf hd).1)

end
end VortexM2.Graded
