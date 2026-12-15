import VortexM2.AngleIntegral

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

/-- R y l is the local test that a lower bound l at height y must pass.
Leaves can integrate different comparison functions exactly. -/
inductive Panels (R : ℝ → ℝ → Prop) : ℝ → ℝ → ℝ → Prop where
  | leaf {a b : ℝ} {f F : ℝ → ℝ} (hab : a ≤ b) (hc : Continuous f)
      (hp : ∀ y ∈ Icc a b, HasDerivAt F (f y) y) (ht : ∀ y ∈ Ioc a b, R y (f y)) :
      Panels R a b (F b - F a)
  | join {a b x h k : ℝ} (hx : x ∈ Icc a b) (left : Panels R a x h)
      (right : Panels R x b k) : Panels R a b (h+k)

variable {R : ℝ → ℝ → Prop} {h k : ℝ}

theorem Panels.affine (hab : a ≤ b) (he : ∀ y ∈ Ioc a b, R y (h+k*y)) :
    Panels R a b ((b-a)*(h+k*(a+b)/2)) := by
  let F (x : ℝ) := h*x + k*x^2/2
  have e : (b-a)*(h+k*(a+b)/2) = F b - F a := by unfold F; ring
  rw [e]
  refine .leaf hab (continuous_const.add (continuous_const.mul continuous_id')) ?_ he
  intro y _
  unfold F
  convert (((hasDerivAt_id' y).const_mul h).add (((hasDerivAt_pow 2 y).const_mul k).div_const 2)) using 1
  norm_num
  ring

theorem Panels.bound {g : ℝ → ℝ} (q : Panels R a b h) (ha : 0 ≤ a) (hb : b ≤ M)
    (hi : Integrable g (heightMeasure M)) (t : ℝ)
    (he : ∀ y ∈ Ioc 0 M, y ≠ t → ∀ z, R y z → z ≤ g y) :
    h ≤ ∫ y in a..b, g y := by
  change IntegrableOn g (Ioc 0 M) volume at hi
  have hgi (x u : ℝ) (hx : 0 ≤ x) (h : x ≤ u) (hu : u ≤ M) :
      IntervalIntegrable g volume x u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hi.mono_set (Ioc_subset_Ioc hx hu))
  induction q with
  | @leaf a b f F hab hc hp ht =>
    have hf := hc.intervalIntegrable (μ := volume) a b
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy =>
      hp y (by rwa [uIcc_of_le hab] at hy)) hf,intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    apply integral_mono_ae hf.1 (hgi a b ha hab hb).1
    have hn : ∀ᵐ y ∂(volume.restrict (Ioc a b)), y ≠ t :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with y hy hx
    exact he y (Ioc_subset_Ioc ha hb hx) hy _ (ht y hx)
  | @join a b x h k hx _ _ ih ij =>
    have hl := ha.trans hx.1
    have hr := hx.2.trans hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgi a x ha hx.1 hr) (hgi x b hl hx.2 hb)]
    exact add_le_add (ih ha hr) (ij hl hb)

end
end VortexM2.Angle
