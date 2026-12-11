import VortexM2.OrthogonalQuadrature

open Set Polynomial Finset MeasureTheory
namespace VortexM2

noncomputable def gauss32P : ℝ[X] :=
  (Finset.range 33).sum fun i => Polynomial.monomial i ((gauss32Coeffs i:ℝ)/(gauss32Coeffs 32:ℝ))

theorem gauss32_leading_coefficient_nonzero : (gauss32Coeffs 32:ℝ) ≠ 0 := by
  have h : gauss32Coeffs 32 ≠ 0 := by decide +kernel
  exact_mod_cast h

theorem gauss32P_eval (x : ℝ) : gauss32P.eval x = gauss32Legendre x/(gauss32Coeffs 32:ℝ) := by
  unfold gauss32P gauss32Legendre
  rw [Finset.sum_div]
  simp only [eval_finset_sum,eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gauss32P_top : gauss32P.coeff 32=1 := by
  unfold gauss32P
  rw [finset_sum_coeff,Finset.sum_eq_single 32]
  · simp only [coeff_monomial,if_pos rfl]
    exact div_self gauss32_leading_coefficient_nonzero
  · intro k _ hk
    simp [coeff_monomial,hk]
  · simp

theorem gauss32P_natDegree : gauss32P.natDegree=32 := by
  apply le_antisymm
  · unfold gauss32P
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · exact le_natDegree_of_ne_zero (by rw [gauss32P_top]; norm_num)

theorem gauss32P_monic : gauss32P.Monic := by
  change gauss32P.coeff gauss32P.natDegree=1
  rw [gauss32P_natDegree,gauss32P_top]

noncomputable def gauss32Node (i : Fin 32) : ℝ := Classical.choose (gauss32_bracket_has_root i)

theorem gauss32Node_bracket (i : Fin 32) :
    gauss32Node i ∈ Ioo (gauss32Bracket i 0:ℝ) (gauss32Bracket i 1:ℝ) :=
  (Classical.choose_spec (gauss32_bracket_has_root i)).1

theorem gauss32Node_root (i : Fin 32) : gauss32P.eval (gauss32Node i)=0 := by
  rw [gauss32P_eval]
  unfold gauss32Node
  rw [(Classical.choose_spec (gauss32_bracket_has_root i)).2,zero_div]

theorem gauss32Node_strictMono : StrictMono gauss32Node := by
  intro i j hij
  have h : (gauss32Bracket i 1:ℝ) < (gauss32Bracket j 0:ℝ) := by
    exact_mod_cast gauss32_brackets_disjoint_rat i j hij
  exact ((gauss32Node_bracket i).2.trans h).trans (gauss32Node_bracket j).1

theorem gauss32Node_interior (i : Fin 32) : gauss32Node i∈Ioo (0:ℝ) 1 := by
  have ha : (0:ℝ)<(gauss32Bracket i 0:ℝ) := by exact_mod_cast (gauss32_bracket_inside_rat i).1
  have hb : (gauss32Bracket i 1:ℝ)<1 := by exact_mod_cast (gauss32_bracket_inside_rat i).2.2
  exact ⟨ha.trans (gauss32Node_bracket i).1,(gauss32Node_bracket i).2.trans hb⟩

theorem gauss32P_orthogonal {q : ℝ[X]} (hq : q.natDegree<32) :
    (∫ x in (0:ℝ)..1, gauss32P.eval x*q.eval x)=0 := by
  have he (x : ℝ) :
      gauss32P.eval x*q.eval x =
        ∑ k∈Finset.range (q.natDegree+1),
          (q.coeff k/(gauss32Coeffs 32:ℝ))*(x^k*gauss32Legendre x) := by
    rw [gauss32P_eval]
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [show (fun x : ℝ => gauss32P.eval x*q.eval x) = _ from funext he,
    intervalIntegral.integral_finset_sum]
  · apply Finset.sum_eq_zero
    intro k hk
    rw [intervalIntegral.integral_const_mul,gauss32_orthogonal_monomial k (by
      have h := Finset.mem_range.mp hk
      omega),mul_zero]
  · intro k _
    exact (continuous_const.mul ((continuous_id.pow k).mul gauss32Legendre_continuous)).intervalIntegrable _ _

noncomputable def gauss32Weight : Fin 32 → ℝ := orthQuadWeight Finset.univ gauss32Node

theorem gauss32_exact_polynomial {p : ℝ[X]} (hp : p.natDegree<64) :
    (∫ s in (0:ℝ)..1, p.eval s) = ∑ i : Fin 32, gauss32Weight i*p.eval (gauss32Node i) := by
  exact orthQuad_exact_of_orthogonal
    (fun _ _ _ _ h => gauss32Node_strictMono.injective h)
    gauss32P_monic (by simp [gauss32P_natDegree])
    (fun i _ => gauss32Node_root i)
    (fun q hq => gauss32P_orthogonal (by simpa using hq))
    (by simpa using hp)

theorem gauss32Weight_nonnegative (i : Fin 32) : 0 ≤ gauss32Weight i := by
  let l := Lagrange.basis Finset.univ gauss32Node i
  let p : ℝ[X] := l^2
  have hX : Set.InjOn gauss32Node (↑(Finset.univ : Finset (Fin 32))) :=
    fun _ _ _ _ h => gauss32Node_strictMono.injective h
  have hDeg : p.natDegree<64 := by
    dsimp only [p,l]
    rw [natDegree_pow,Lagrange.natDegree_basis hX (Finset.mem_univ i)]
    norm_num
  have h := gauss32_exact_polynomial hDeg
  have he : (∑ j : Fin 32, gauss32Weight j*p.eval (gauss32Node j)) = gauss32Weight i := by
    rw [Finset.sum_eq_single i]
    · simp [p,l,Lagrange.eval_basis_self hX (Finset.mem_univ i)]
    · intro j hj hji
      simp [p,l,Lagrange.eval_basis_of_ne hji.symm hj]
    · simp
  rw [he] at h
  rw [←h]
  exact intervalIntegral.integral_nonneg (by norm_num) fun s _ => by
    simp only [p,eval_pow]
    positivity

theorem gauss32Weight_mass : (∑ i : Fin 32, gauss32Weight i) = 1 := by
  have h := gauss32_exact_polynomial (p:=(1:ℝ[X])) (by simp)
  simpa [intervalIntegral.integral_const] using h.symm

#print axioms gauss32_exact_polynomial
#print axioms gauss32Weight_nonnegative
end VortexM2
