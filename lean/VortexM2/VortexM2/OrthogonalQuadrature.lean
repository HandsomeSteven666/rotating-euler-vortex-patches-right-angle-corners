import VortexM2.Gauss32RootBrackets
import Mathlib.LinearAlgebra.Lagrange

open Finset Polynomial MeasureTheory Set
namespace VortexM2

theorem quad_poly_continuous (p : ℝ[X]) : Continuous (fun x => p.eval x) := by
  conv in (p.eval _) => rw [p.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow i)

noncomputable def orthQuadWeight {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (x : ι → ℝ) (i : ι) : ℝ := ∫ s in (0:ℝ)..1, (Lagrange.basis J x i).eval s

theorem orthQuad_exact_low_degree {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {x : ι→ℝ} (hx : Set.InjOn x J) {p : ℝ[X]} (hp : p.degree < J.card) :
    (∫ s in (0:ℝ)..1, p.eval s) = ∑ i∈J, orthQuadWeight J x i*p.eval (x i) := by
  have he := Lagrange.eq_interpolate hx hp
  rw [Lagrange.interpolate_apply] at he
  conv_lhs => rw [he]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    unfold orthQuadWeight
    ring
  · intro i _
    exact (continuous_const.mul (quad_poly_continuous _)).intervalIntegrable _ _

theorem orthQuad_exact_of_orthogonal {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {x : ι→ℝ} (hx : Set.InjOn x J) {P : ℝ[X]} (hP : P.Monic)
    (hdeg : P.natDegree=J.card) (hroot : ∀ i∈J, P.eval (x i)=0)
    (horth : ∀ q : ℝ[X], q.natDegree<J.card → (∫ s in (0:ℝ)..1, P.eval s*q.eval s)=0)
    {p : ℝ[X]} (hp : p.natDegree<2*J.card) :
    (∫ s in (0:ℝ)..1, p.eval s) = ∑ i∈J, orthQuadWeight J x i*p.eval (x i) := by
  let q := p /ₘ P
  let r := p %ₘ P
  have he : r+P*q=p := modByMonic_add_div _ hP
  have hr : r.degree<J.card := by
    have hh := degree_modByMonic_lt p hP
    simpa only [degree_eq_natDegree hP.ne_zero,hdeg] using hh
  have hq : q.natDegree<J.card := by
    change (p /ₘ P).natDegree<J.card
    rw [natDegree_divByMonic _ hP,hdeg]
    omega
  have hev (s : ℝ) : p.eval s = r.eval s+P.eval s*q.eval s := by
    rw [← he,eval_add,eval_mul]
  calc
    _ = (∫ s in (0:ℝ)..1, r.eval s+P.eval s*q.eval s) :=
      intervalIntegral.integral_congr fun s _ => hev s
    _ = (∫ s in (0:ℝ)..1, r.eval s) := by
      rw [intervalIntegral.integral_add ((quad_poly_continuous _).intervalIntegrable _ _)
        (((quad_poly_continuous _).mul (quad_poly_continuous _)).intervalIntegrable _ _),
        horth q hq,add_zero]
    _ = ∑ i∈J, orthQuadWeight J x i*r.eval (x i) := orthQuad_exact_low_degree hx hr
    _ = _ := by apply Finset.sum_congr rfl; intro i hi; rw [hev,hroot i hi,zero_mul,add_zero]

#print axioms orthQuad_exact_of_orthogonal
end VortexM2
