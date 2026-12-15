import VortexM2.SharpBound

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def prim (x : ℝ) := 353/100*x-314/100*x^2+566/300*x^3-3/10*x^5

theorem prim_deriv (x : ℝ) : HasDerivAt prim (quartic x) x := by
  unfold prim quartic
  convert (((((hasDerivAt_id' x).const_mul (353/100)).sub
    ((hasDerivAt_pow 2 x).const_mul (314/100))).add
    ((hasDerivAt_pow 3 x).const_mul (566/300))).sub
    ((hasDerivAt_pow 5 x).const_mul (3/10))) using 1
  norm_num
  ring

theorem replace {f g : ℝ → ℝ} (h : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (he : ∀ z ∈ Ioc a b, g z = f z) : IntervalIntegrable g volume a b ∧
    (∫ z in a..b, g z) = (∫ z in a..b, f z) := by
  have ha : g =ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with z hz using he z hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h,intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le h]
  exact ⟨hf.1.congr ha.symm,integral_congr_ae ha⟩

theorem near_cost (hd : 0 < d) :
    IntervalIntegrable (envelope d) volume 0 (cut d) ∧
    (∫ x in (0:ℝ)..cut d, envelope d x) = 1371792/1000000*d^2 := by
  let f (x : ℝ) := d*quartic (x/d)
  have hc : Continuous f := by unfold f quartic; fun_prop
  have hh (x : ℝ) : HasDerivAt (fun z => d^2*prim (z/d)) (f x) x := by
    convert (((prim_deriv (x/d)).comp x ((hasDerivAt_id' x).div_const d)).const_mul (d^2)) using 1
    unfold f
    field_simp
    ring
  have hi := hc.intervalIntegrable (μ := volume) 0 (cut d)
  obtain ⟨i,h⟩ := replace (by unfold cut; positivity) hi (g := envelope d)
    (fun _ hx => if_pos hx.2)
  refine ⟨i,?_⟩
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x) hi,cut,
    mul_div_cancel_right₀ _ hd.ne',zero_div,prim,prim]
  ring

theorem log_bound : Real.log (5/3) ≤ 511/1000 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 511/1000) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem cost (hd : 0 < d) (ht : d ≤ t) :
    IntervalIntegrable (envelope d) volume 0 t ∧
    (∫ v in (0:ℝ)..t, envelope d v) ≤ (1883/1000+Real.log (t/d))*d^2 := by
  have h1 := hd.trans_le ht
  have h0 : 0 < cut d := by unfold cut; positivity
  obtain ⟨i,h⟩ := near_cost hd
  obtain ⟨j,hj⟩ := replace (by unfold cut; linarith : cut d ≤ t)
    ((Tip.powers h0 h1).1.const_mul (d^2)) (g := envelope d) (fun _ hx => if_neg hx.1.not_le)
  refine ⟨i.trans j,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i j,h,hj,intervalIntegral.integral_const_mul,
    integral_inv_of_pos h0 h1,show t/cut d = t/d*(5/3) by unfold cut; ring,
    Real.log_mul (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right log_bound (sq_nonneg d),sq_nonneg d]

#print axioms cost

end
end VortexM2.Sharp
