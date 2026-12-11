import VortexM2.AnnularFourierExpansion

open Set MeasureTheory Complex Filter
open scoped Topology
namespace VortexM2

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem circleMap_unit_neg (θ : ℝ) :
    circleMap 0 1 (-θ) = (circleMap 0 1 θ)⁻¹ := by
  simp only [circleMap,zero_add,Complex.ofReal_one,one_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem annularCoeff_even {H : ℂ→ℂ} (h : ∀ w, w≠0 → H w⁻¹ = H w) (k : ℤ) :
    annularCoeff H 1 (-k) = annularCoeff H 1 k := by
  rw [annularCoeff_eq_fourierCoeff,annularCoeff_eq_fourierCoeff,
      fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  simp only [neg_neg,unitCircleTrace,fourier_eq_circleMap_zpow,zpow_one,Complex.real_smul]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]
  congr 1
  simp only [smul_eq_mul]
  have he : (∫ s in -Real.pi..Real.pi,
      (fun θ : ℝ => (circleMap 0 1 θ)^(-k)*H (circleMap 0 1 θ)) (-s)) =
      ∫ s in -Real.pi..Real.pi, (circleMap 0 1 s)^(-k)*H (circleMap 0 1 s) := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg
      (f:=fun θ : ℝ => (circleMap 0 1 θ)^(-k)*H (circleMap 0 1 θ))
      (a:=-Real.pi) (b:=Real.pi)
  rw [← he]
  apply intervalIntegral.integral_congr
  intro θ _
  change (circleMap 0 1 θ)^k*H (circleMap 0 1 θ) =
    (circleMap 0 1 (-θ))^(-k)*H (circleMap 0 1 (-θ))
  rw [circleMap_unit_neg,h _ (circleMap_ne_center (by norm_num)),inv_zpow,zpow_neg,inv_inv]

theorem circleMap_unit_pow_add_inv (n : ℕ) (θ : ℝ) :
    (circleMap 0 1 θ)^(n:ℤ)+(circleMap 0 1 θ)^(-(n:ℤ)) =
      2*(chebEval n (Real.cos θ):ℂ) := by
  rw [chebEval_cos,Complex.ofReal_cos]
  simp only [circleMap,zero_add,Complex.ofReal_one,one_mul,← Complex.exp_int_mul,
    Complex.ofReal_mul,Complex.ofReal_natCast,Int.cast_natCast,Int.cast_neg]
  rw [Complex.cos]
  ring_nf

set_option maxHeartbeats 2000000 in
theorem laurent_paired_sum {f : ℤ→ℂ} (hf : Summable f) :
    (∑' k, f k) = f 0+∑' n : ℕ, (f ((n+1:ℕ):ℤ)+f (Int.negSucc n)) := by
  let e := Equiv.intEquivNatSumNat.symm
  have he := (e.tsum_eq f).symm
  rw [he]
  have hnat : Summable (fun n : ℕ => f (n:ℤ)) := hf.comp_injective Int.ofNat_injective
  have hsuc : Summable (fun n : ℕ => f ((n+1:ℕ):ℤ)) :=
    hnat.comp_injective (fun a b hh => Nat.add_right_cancel hh)
  have hneg : Summable (fun n : ℕ => f (Int.negSucc n)) := hf.comp_injective (fun _ _ h => Int.negSucc.inj h)
  rw [Summable.tsum_sum (f:=fun z : ℕ ⊕ ℕ => f (e z))
    (show Summable ((fun z : ℕ ⊕ ℕ => f (e z)) ∘ Sum.inl) from hnat)
    (show Summable ((fun z : ℕ ⊕ ℕ => f (e z)) ∘ Sum.inr) from hneg)]
  change ((∑' n : ℕ, f (n:ℤ))+(∑' n : ℕ, f (Int.negSucc n))) = _
  rw [hnat.tsum_eq_zero_add,hsuc.tsum_add hneg]
  ring

#print axioms annularCoeff_even
#print axioms laurent_paired_sum
end VortexM2
