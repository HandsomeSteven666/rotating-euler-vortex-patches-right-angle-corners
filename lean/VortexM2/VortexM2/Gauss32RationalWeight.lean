import VortexM2.ExactGauss32

open Set Finset Polynomial MeasureTheory
namespace VortexM2

theorem abs_prod_sub_prod_le_card {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {δ : ℝ}
    (ha : ∀ i∈s, |a i|≤1) (hb : ∀ i∈s, |b i|≤1)
    (hc : ∀ i∈s, |a i-b i|≤δ) (hδ : 0≤δ) :
    |(∏ i∈s, a i)-(∏ i∈s, b i)|≤s.card*δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have haa : |∏ j∈s, a j|≤1 := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => ha j (mem_insert_of_mem hj))
    have hbb := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj)) (fun j hj => hc j (mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    have he : a i*(∏ j∈s, a j)-b i*(∏ j∈s, b j) =
        (a i-b i)*(∏ j∈s, a j)+b i*((∏ j∈s, a j)-(∏ j∈s, b j)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul (hc i (mem_insert_self _ _)) haa (abs_nonneg _) hδ
    have h2 := mul_le_mul (hb i (mem_insert_self _ _)) hbb (abs_nonneg _) zero_le_one
    linarith

def gauss32ApproxNode (i : Fin 32) : ℚ := gauss32Bracket i 0

theorem gauss32ApproxNode_mem (i : Fin 32) : (gauss32ApproxNode i:ℝ)∈Icc (0:ℝ) 1 := by
  have ha := gauss32_bracket_inside_rat i
  exact ⟨by exact_mod_cast ha.1.le, by exact_mod_cast ha.2.1.le.trans ha.2.2.le⟩

theorem gauss32Node_approx (i : Fin 32) :
    |gauss32Node i-(gauss32ApproxNode i:ℝ)|≤(2:ℝ)^(-128:ℤ) := by
  have h := gauss32Node_bracket i
  unfold gauss32ApproxNode
  rw [abs_of_nonneg (sub_nonneg.mpr h.1.le), zpow_neg]
  have hs : (gauss32Bracket i 1:ℝ)-(gauss32Bracket i 0:ℝ) = ((2:ℝ)^128)⁻¹ := by
    unfold gauss32Bracket
    push_cast
    rw [←sub_div]
    ring
  have h' := sub_le_sub_right h.2.le (gauss32Bracket i 0:ℝ)
  exact h'.trans_eq hs

def gauss32ApproxDen (i : Fin 32) : ℚ :=
  ∏ j∈(Finset.univ.erase i), (gauss32ApproxNode i-gauss32ApproxNode j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gauss32ApproxDen_rat (i : Fin 32) :
    (2:ℚ)^(-58:ℤ) ≤ |gauss32ApproxDen i| := by
  fin_cases i <;> decide +kernel

theorem gauss32ApproxDen_real (i : Fin 32) :
    (2:ℝ)^(-58:ℤ) ≤ |∏ j∈(Finset.univ.erase i),
        ((gauss32ApproxNode i:ℝ)-(gauss32ApproxNode j:ℝ))| := by
  have H : (((2:ℚ)^(-58:ℤ):ℚ):ℝ) ≤ (|gauss32ApproxDen i|:ℝ) :=
    by simpa only [Rat.cast_abs] using (Rat.cast_le.mpr (gauss32ApproxDen_rat i) : (((2:ℚ)^(-58:ℤ):ℚ):ℝ) ≤ ((|gauss32ApproxDen i|:ℚ):ℝ))
  unfold gauss32ApproxDen at H
  push_cast at H
  exact H


noncomputable def gauss32ApproxBasis (i : Fin 32) : ℝ[X] :=
  Lagrange.basis Finset.univ (fun j => (gauss32ApproxNode j:ℝ)) i

theorem gauss32ApproxBasis_eval (i : Fin 32) (x : ℝ) :
    (gauss32ApproxBasis i).eval x =
      (∏ j∈(Finset.univ.erase i), (x-(gauss32ApproxNode j:ℝ))) /
      (∏ j∈(Finset.univ.erase i), ((gauss32ApproxNode i:ℝ)-(gauss32ApproxNode j:ℝ))) := by
  simp only [gauss32ApproxBasis,Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X,
    Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv,mul_comm]

theorem gauss32ApproxNode_injective : Function.Injective gauss32ApproxNode := by
  have hm : StrictMono gauss32ApproxNode := by
    intro i j h
    exact ((gauss32_bracket_inside_rat i).2.1).trans (gauss32_brackets_disjoint_rat i j h)
  exact hm.injective

theorem gauss32ApproxBasis_close (i j : Fin 32) :
    |(gauss32ApproxBasis i).eval (gauss32Node j)-(if i=j then 1 else 0)| ≤ 1/10^19 := by
  let a : Fin 32 → ℝ := fun k => (gauss32ApproxNode k:ℝ)
  let S := Finset.univ.erase i
  let D := ∏ k∈S, (a i-a k)
  have hE : (gauss32ApproxBasis i).eval (a j)=(if i=j then 1 else 0) := by
    split_ifs with h
    · subst j
      exact Lagrange.eval_basis_self
        (fun _ _ _ _ h => gauss32ApproxNode_injective (Rat.cast_injective h)) (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  rw [←hE,gauss32ApproxBasis_eval,gauss32ApproxBasis_eval,←sub_div,abs_div]
  apply (div_le_iff₀ (by
    apply lt_of_lt_of_le _ (gauss32ApproxDen_real i)
    positivity)).2
  change |(∏ k∈S, (gauss32Node j-a k))-(∏ k∈S, (a j-a k))|≤1/10^19*|D|
  have h₀ (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) : |x-y|≤1 :=
    abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hj := gauss32Node_interior j
  have hbound := abs_prod_sub_prod_le_card S
    (a:=fun k => gauss32Node j-a k) (b:=fun k => a j-a k) (δ:=(2:ℝ)^(-128:ℤ))
    (fun k _ => h₀ _ _ ⟨hj.1.le,hj.2.le⟩ (gauss32ApproxNode_mem k))
    (fun k _ => h₀ _ _ (gauss32ApproxNode_mem j) (gauss32ApproxNode_mem k))
    (fun k _ => by
      rw [show gauss32Node j-a k-(a j-a k)=gauss32Node j-a j by ring]
      exact gauss32Node_approx j) (by positivity)
  have hcard : S.card=31 := by simp [S]
  have hlo : (2:ℝ)^(-58:ℤ)≤|D| := gauss32ApproxDen_real i
  rw [hcard] at hbound
  refine hbound.trans ((show (31:ℝ)*(2:ℝ)^(-128:ℤ)≤(1/10^19)*(2:ℝ)^(-58:ℤ) by norm_num).trans ?_)
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

noncomputable def gauss32ApproxWeightReal (i : Fin 32) : ℝ :=
  ∫ x in (0:ℝ)..1, (gauss32ApproxBasis i).eval x

theorem gauss32ApproxWeightReal_close (i : Fin 32) :
    |gauss32ApproxWeightReal i-gauss32Weight i|≤1/10^19 := by
  have hdeg : (gauss32ApproxBasis i).natDegree<64 := by
    unfold gauss32ApproxBasis
    rw [Lagrange.natDegree_basis
          (fun _ _ _ _ h => gauss32ApproxNode_injective (Rat.cast_injective h)) (Finset.mem_univ i)]
    simp
  have he : gauss32ApproxWeightReal i =
      ∑ j : Fin 32, gauss32Weight j*(gauss32ApproxBasis i).eval (gauss32Node j) :=
    gauss32_exact_polynomial hdeg
  have hsingle : (∑ j : Fin 32, gauss32Weight j*(if i=j then 1 else 0))=gauss32Weight i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  rw [he,←hsingle,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [←mul_sub,abs_mul,abs_of_nonneg (gauss32Weight_nonnegative _)]
  calc
    _ ≤ ∑ j : Fin 32, gauss32Weight j*(1/10^19) :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (gauss32ApproxBasis_close i j) (gauss32Weight_nonnegative j))
    _ = 1/10^19 := by rw [←Finset.sum_mul,gauss32Weight_mass,one_mul]

#print axioms gauss32ApproxWeightReal_close

noncomputable def gauss32ApproxBasisRat (i : Fin 32) : ℚ[X] :=
  ∏ j∈(Finset.univ.erase i), C (gauss32ApproxNode i-gauss32ApproxNode j)⁻¹ * (X-C (gauss32ApproxNode j))

noncomputable def gauss32ApproxWeight (i : Fin 32) : ℚ :=
  (Finset.range 32).sum (fun k => (gauss32ApproxBasisRat i).coeff k/((k:ℚ)+1))

theorem gauss32ApproxBasis_cast (i : Fin 32) :
    (gauss32ApproxBasisRat i).map (Rat.castHom ℝ)=gauss32ApproxBasis i := by
  simp only [gauss32ApproxBasisRat,gauss32ApproxBasis,Lagrange.basis,Lagrange.basisDivisor,
    Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,
    Rat.cast_inv,Rat.cast_sub]
  apply Finset.prod_congr rfl
  intro j _
  change C (((gauss32ApproxNode i-gauss32ApproxNode j)⁻¹:ℚ):ℝ) * (X-C (gauss32ApproxNode j:ℝ)) = _
  push_cast
  rfl

theorem gauss32ApproxWeight_cast (i : Fin 32) :
    (gauss32ApproxWeight i:ℝ) = gauss32ApproxWeightReal i := by
  let l := gauss32ApproxBasis i
  have hdeg : l.natDegree=31 := by
    unfold l gauss32ApproxBasis
    rw [Lagrange.natDegree_basis
      (fun _ _ _ _ h => gauss32ApproxNode_injective (Rat.cast_injective h)) (Finset.mem_univ i)]
    simp
  have he (x : ℝ) : l.eval x = (Finset.range 32).sum (fun k => l.coeff k*x^(k+0)) := by
    conv_lhs => rw [l.as_sum_range_C_mul_X_pow]
    simp only [hdeg,show 31+1=32 by omega,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,Nat.add_zero]
  unfold gauss32ApproxWeightReal
  change (gauss32ApproxWeight i:ℝ) = ∫ x in (0:ℝ)..1, l.eval x
  simp_rw [he]
  rw [integral_unit_monomial_sum]
  unfold gauss32ApproxWeight
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  have hc : l.coeff k = ((gauss32ApproxBasisRat i).coeff k:ℝ) := by
    rw [show l=gauss32ApproxBasis i by rfl,←gauss32ApproxBasis_cast,Polynomial.coeff_map]
    rfl
  rw [hc, add_zero]

theorem gauss32ApproxWeight_close (i : Fin 32) :
    |(gauss32ApproxWeight i:ℝ)-gauss32Weight i|≤1/10^19 := by
  rw [gauss32ApproxWeight_cast]
  exact gauss32ApproxWeightReal_close i

#print axioms gauss32ApproxWeight_close
end VortexM2
