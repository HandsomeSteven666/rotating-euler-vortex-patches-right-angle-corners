import VortexM2.ShortFitValue

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

/-- Transfer integrability along with the identity. No endpoint continuity
of the density is assumed. -/
def Transport (F G : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable G volume 0 1 ∧
    (∫ s in a..b, F s) = ∫ x in (0:ℝ)..1, G x

theorem transport {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable F volume a b) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : InjOn f (Icc 0 1)) (he : f '' Icc 0 1 = Icc a b) :
    Transport F (fun x => |f' x| * F (f x)) a b := by
  have hv (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) := (hd x).hasDerivWithinAt (s:=Icc 0 1)
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hv hf F
  have hk := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hv hf F
  rw [he,← uIcc_of_le hab,← intervalIntegrable_iff'] at hj
  rw [he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le zero_le_one] at hk
  refine ⟨?_,hk⟩
  rw [intervalIntegrable_iff',uIcc_of_le zero_le_one]
  exact hj.mp hi

theorem zero (F : ℝ → ℝ) (a : ℝ) : Transport F (fun _ => 0) a a := by
  refine ⟨continuous_const.intervalIntegrable _ _,?_⟩
  simp

def power (F : ℝ → ℝ) (a b : ℝ) (x : ℝ) :=
  |(b-a)*(12*x^11)| * F (a+(b-a)*x^12)

theorem up (hab : a ≤ b) (hi : IntervalIntegrable F volume a b) :
    Transport F (power F a b) a b := by
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [show power F a a = fun _ => 0 by funext x;simp [power]]
    exact zero F a
  let f (x : ℝ) := a+(b-a)*x^12
  have hd (x : ℝ) : HasDerivAt f ((b-a)*(12*x^11)) x := by
    simpa only [f,Nat.cast_ofNat] using ((hasDerivAt_pow 12 x).const_mul (b-a)).const_add a
  have hs : StrictMonoOn f (Icc 0 1) := fun x hx y _ he =>
    add_lt_add_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hx.1 (by decide : 12 ≠ 0))
      (sub_pos.mpr h)) _
  apply transport h.le hi hd hs.injOn
  have hc : Continuous f := by unfold f;fun_prop
  have he : f '' Icc 0 1 = Icc (f 0) (f 1) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one hc.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hs.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1,
      hs.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2⟩
  simpa [f] using he

theorem down (hab : a ≤ b) (hi : IntervalIntegrable F volume a b) :
    Transport F (power F b a) a b := by
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [show power F a a = fun _ => 0 by funext x;simp [power]]
    exact zero F a
  let f (x : ℝ) := b+(a-b)*x^12
  have hd (x : ℝ) : HasDerivAt f ((a-b)*(12*x^11)) x := by
    simpa only [f,Nat.cast_ofNat] using ((hasDerivAt_pow 12 x).const_mul (a-b)).const_add b
  have hs : StrictAntiOn f (Icc 0 1) := fun x hx y _ he =>
    add_lt_add_left (mul_lt_mul_of_neg_left (pow_lt_pow_left₀ he hx.1 (by decide : 12 ≠ 0))
      (sub_neg.mpr h)) _
  apply transport h.le hi hd hs.injOn
  have hc : Continuous f := by unfold f;fun_prop
  have he : f '' Icc 0 1 = Icc (f 1) (f 0) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc' zero_le_one hc.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hs.antitoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2,
      hs.antitoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1⟩
  simpa [f] using he

def expo (F : ℝ → ℝ) (a b : ℝ) (x : ℝ) :=
  |a*(Real.exp (Real.log (b/a)*x)*Real.log (b/a))| *
    F (a*Real.exp (Real.log (b/a)*x))

theorem tail (ha : 0 < a) (hab : a ≤ b) (hi : IntervalIntegrable F volume a b) :
    Transport F (expo F a b) a b := by
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [show expo F a a = fun _ => 0 by funext x;simp [expo,div_self ha.ne']]
    exact zero F a
  let r := Real.log (b/a)
  let f (x : ℝ) := a*Real.exp (r*x)
  have hr : 0 < r := Real.log_pos ((one_lt_div ha).mpr h)
  have hd (x : ℝ) : HasDerivAt f (a*(Real.exp (r*x)*r)) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul r).exp.const_mul a)
  have hs : StrictMono f := fun _ _ he =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left he hr)) ha
  apply transport h.le hi hd hs.injective.injOn
  have hc : Continuous f := by unfold f;fun_prop
  have he : f '' Icc 0 1 = Icc (f 0) (f 1) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one hc.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hs.monotone hx.1,hs.monotone hx.2⟩
  have hb := ha.trans h
  simpa [f,r,Real.exp_log (div_pos hb ha),mul_div_cancel₀ _ ha.ne'] using he

end
end VortexM2.Graded
