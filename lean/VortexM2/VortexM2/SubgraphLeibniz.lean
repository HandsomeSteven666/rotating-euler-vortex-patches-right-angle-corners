import VortexM2.PeriodicSubgraphFTC
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
namespace VortexM2

theorem unitInterval_hasDeriv_integral
    {F F' : ℝ → ℝ → ℝ} {s R : ℝ} (hR : 0<R)
    (hF : ∀ x, Continuous (F x)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ x∈Metric.ball s R, ∀ u, HasDerivAt (fun q => F q u) (F' x u) x) :
    HasDerivAt (fun x => ∫ u in (0:ℝ)..1, F x u) (∫ u in (0:ℝ)..1, F' s u) s := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s R).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).bddAbove_image hF'.norm.continuousOn
  have hbdd : ∀ᵐ u ∂μ, ∀ x∈Metric.ball s R, ‖F' x u‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with u hu
    intro x hx
    exact hC ⟨(x,u), ⟨Metric.ball_subset_closedBall hx, hu.1.le, hu.2⟩, rfl⟩
  have hF'm : Continuous (F' s) := hF'.comp (continuous_const.prodMk continuous_id)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := s) (bound := fun _ => C) (ε := R) hR
    (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable))
    ((hF s).intervalIntegrable (μ := volume) 0 1).1 hF'm.aestronglyMeasurable hbdd
    (integrable_const C) (ae_of_all _ (fun u x hx => hd x hx u))).2
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using h

theorem unitInterval_radial_product
    {f fp : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (hfp : Continuous fp)
    (hd : ∀ y, HasDerivAt f (fp y) y) :
    (∫ u in (0:ℝ)..1, f (u*b)+u*b*fp (u*b)) = f b := by
  have hh (u : ℝ) : HasDerivAt (fun v : ℝ => v*f (v*b))
      (f (u*b)+u*b*fp (u*b)) u := by
    have h := (hasDerivAt_id u).mul ((hd (u*b)).scomp u ((hasDerivAt_id u).mul_const b))
    convert h using 1; simp [id]; ring
  have hi : IntervalIntegrable (fun u => f (u*b)+u*b*fp (u*b)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh u) hi

theorem subgraph_upperLimit_hasDeriv
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {G G' : ℝ → ℝ} (hg : Continuous G) (hg' : Continuous G')
    {s R : ℝ} (hR : 0<R)
    (hG : ∀ x∈Metric.ball s R, HasDerivAt G (G' x) x) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..G x, f (x,y))
      ((∫ y in (0:ℝ)..G s, fderiv ℝ f (s,y) (1,0)) + G' s*f (s,G s)) s := by
  let F (x u : ℝ) := G x*f (x,u*G x)
  let F' (x u : ℝ) := G x*fderiv ℝ f (x,u*G x) (1,0) +
    G' x*(f (x,u*G x)+u*G x*fderiv ℝ f (x,u*G x) (0,1))
  have hfc := hf.continuous
  have hdf := hf.continuous_fderiv_apply (by norm_num : (1:WithTop ℕ∞)≤1)
  have hF (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have hF' : Continuous (Function.uncurry F') := by
    change Continuous (fun p : ℝ×ℝ => F' p.1 p.2)
    unfold F'
    fun_prop
  have hd (x : ℝ) (hx : x∈Metric.ball s R) (u : ℝ) :
      HasDerivAt (fun q => F q u) (F' x u) x := by
    have h := (hf.differentiable (by norm_num) (x,u*G x)).hasFDerivAt
    have hparam := (hasDerivAt_id x).prodMk ((hG x hx).const_mul u)
    have hr := (hG x hx).mul (HasFDerivAt.comp_hasDerivAt x h hparam)
    have hv : ((1:ℝ),u*G' x) = (1,0) + (u*G' x) • ((0:ℝ),(1:ℝ)) := by
      ext <;> simp
    change HasDerivAt _ (G' x*f (x,u*G x) + G x*fderiv ℝ f (x,u*G x) (1,u*G' x)) x at hr
    rw [hv,map_add,map_smul] at hr
    convert hr using 1
    simp only [F',smul_eq_mul]
    ring
  have h := unitInterval_hasDeriv_integral hR hF hF' hd
  have FU (x : ℝ) : (∫ u in (0:ℝ)..1, F x u) = ∫ y in (0:ℝ)..G x, f (x,y) := by
    simp only [F,intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun y => f (x,y))
        (a:=(0:ℝ)) (b:=1) (G x))
  have hI : (∫ u in (0:ℝ)..1, F' s u) =
      (∫ y in (0:ℝ)..G s, fderiv ℝ f (s,y) (1,0)) + G' s*f (s,G s) := by
    let fs (u : ℝ) := f (s,u)
    let fs' (u : ℝ) := fderiv ℝ f (s,u) (0,1)
    have hc : Continuous fs := by unfold fs; fun_prop
    have hc' : Continuous fs' := by unfold fs'; fun_prop
    have hfs (y : ℝ) : HasDerivAt fs (fs' y) y := by
      have hh := (hf.differentiable (by norm_num) (s,y)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt y hh
        ((hasDerivAt_const (x:=y) s).prodMk (hasDerivAt_id y))
    have h₁ : Continuous (fun u : ℝ => G s*fderiv ℝ f (s,u*G s) (1,0)) := by fun_prop
    have h₂ : Continuous (fun u : ℝ => G' s*(fs (u*G s)+u*G s*fs' (u*G s))) := by fun_prop
    unfold F'
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    change G s*(∫ u in (0:ℝ)..1, fderiv ℝ f (s,u*G s) (1,0)) +
      G' s*(∫ u in (0:ℝ)..1, fs (u*G s)+u*G s*fs' (u*G s)) = _
    rw [unitInterval_radial_product hc hc' hfs]
    congr 1
    simpa only [smul_eq_mul,zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun y => fderiv ℝ f (s,y) (1,0))
        (a:=(0:ℝ)) (b:=1) (G s))
  rw [funext FU,hI] at h
  exact h

#print axioms unitInterval_hasDeriv_integral
#print axioms unitInterval_radial_product
#print axioms subgraph_upperLimit_hasDeriv
end VortexM2
