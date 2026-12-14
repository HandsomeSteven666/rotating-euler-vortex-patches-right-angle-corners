import VortexM2.BandTrace
import VortexM2.ResidualContinuity
import VortexM2.ResidualAngle

/-! Angular monotonicity by horizontal sections. Each nonempty superlevel
set is a tail interval, up to one endpoint. Opposite logarithms give an
explicit nonnegative derivative on that interval. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Band
open Sector
noncomputable section

variable {m : ℕ} {G L U : ℝ → ℝ} {M κ y t : ℝ}

def tail (r t y d : ℝ) := ∫ s in r..Real.pi, kernelW d t s y

theorem tail_laws {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (hy : 0 < y) (hne : t ≠ y) :
    Continuous (tail r t y) ∧ MonotoneOn (tail r t y) (Icc 0 Real.pi) ∧
      (r ∈ Ioo 0 Real.pi → StrictMonoOn (tail r t y) (Icc 0 Real.pi)) := by
  let f (s : ℝ) := Real.log (kernelN s (t-y))
  let J (x : ℝ) := ∫ s in (0:ℝ)..x, f s
  let A (s : ℝ) := 2*t+2*Real.log (kernelN s y)
  have hA : Continuous A := continuous_const.add
    (continuous_const.mul (log_kernelN_continuous hy.ne'))
  have hf : Continuous f := log_kernelN_continuous (sub_ne_zero.mpr hne)
  have hj (x : ℝ) : HasDerivAt J (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hj' (a b : ℝ) : (∫ s in a..b, f s) = J b - J a := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a b)
    unfold J
    linarith
  have he : tail r t y = fun d =>
      (∫ s in r..Real.pi, A s) - (J (Real.pi-d)-J (r-d)) - (J (Real.pi+d)-J (r+d)) := by
    funext d
    have hm : Continuous (fun s => f (s-d)) := hf.comp (continuous_id.sub continuous_const)
    have hp : Continuous (fun s => f (s+d)) := hf.comp (continuous_id.add continuous_const)
    change (∫ s in r..Real.pi, A s - f (s-d) - f (s+d)) = _
    rw [intervalIntegral.integral_sub ((hA.sub hm).intervalIntegrable _ _) (hp.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,hj',hj']
  have hd (x : ℝ) : HasDerivAt (tail r t y) (f (r+x) - f (r-x)) x := by
    have hsub (c : ℝ) := (hj (c-x)).comp x ((hasDerivAt_id' x).const_sub c)
    have hadd (c : ℝ) := (hj (c+x)).comp x ((hasDerivAt_id' x).const_add c)
    have hx : f (Real.pi+x) = f (Real.pi-x) := by
      simp only [f,kernelN,add_comm Real.pi x,Real.cos_add_pi,Real.cos_pi_sub]
    rw [he]
    convert (((hsub Real.pi).sub (hsub r)).const_sub
      (∫ s in r..Real.pi, A s)).sub ((hadd Real.pi).sub (hadd r)) using 1
    rw [hx]
    ring
  have hc : Continuous (tail r t y) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine ⟨hc,monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) ?_,?_⟩
  case refine_2 =>
    intro hr'
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv,sub_pos]
    apply Real.log_lt_log (kernelN_angle_pos (sub_ne_zero.mpr hne) _)
    unfold kernelN
    rw [Real.cos_add,Real.cos_sub]
    linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi hr'.1 hr'.2)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  intro x hx
  have hx' : x ∈ Icc 0 Real.pi := interior_subset hx
  apply sub_nonneg.mpr
  apply Real.log_le_log (kernelN_angle_pos (sub_ne_zero.mpr hne) _)
  unfold kernelN
  rw [Real.cos_add,Real.cos_sub]
  linarith [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)]

theorem tail_mono {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (hy : 0 < y) (hne : t ≠ y) :
    Continuous (tail r t y) ∧ MonotoneOn (tail r t y) (Icc 0 Real.pi) :=
  ⟨(tail_laws hr hy hne).1,(tail_laws hr hy hne).2.1⟩

def slice (m : ℕ) (G : ℝ → ℝ) (t d : ℝ) (p : ℝ × ℝ) :=
  (heightSubgraph G).indicator (fun p => weight m p.2 * kernelW d t p.1 p.2) p

def layer (m : ℕ) (G : ℝ → ℝ) (t d y : ℝ) := ∫ s, slice m G t d (s,y) ∂Sector.μ

def cutHeight (G : ℝ → ℝ) (y : ℝ) :=
  sInf (insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s})

theorem layer_cut (m : ℕ) (hg : Monotone G) (t y : ℝ) :
    cutHeight G y ∈ Icc (0:ℝ) Real.pi ∧
    ∀ d, layer m G t d y = weight m y * tail (cutHeight G y) t y d := by
  let A := {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  let S := insert Real.pi A
  let r := sInf S
  have hne : S.Nonempty := ⟨_,mem_insert _ _⟩
  have h0 : 0 ∈ lowerBounds S := by
    rintro s (rfl|h)
    · exact Real.pi_pos.le
    · exact h.1.1.le
  have hr0 := le_csInf hne h0
  have hrπ : r ≤ Real.pi := csInf_le ⟨0,h0⟩ (mem_insert _ _)
  refine ⟨⟨hr0,hrπ⟩,fun d => ?_⟩
  change layer m G t d y = weight m y * tail r t y d
  let F (s : ℝ) := weight m y * kernelW d t s y
  have he : (fun s => slice m G t d (s,y)) =ᵐ[Sector.μ] (Ioc r Real.pi).indicator F := by
    have ha : ∀ᵐ s ∂Sector.μ, s ≠ r := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc] with s hsr hs
    have hx : (s,y) ∈ heightSubgraph G ↔ s ∈ Ioc r Real.pi := by
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne (csInf_le ⟨0,h0⟩ (mem_insert_of_mem _ (show s ∈ A from ⟨hs,h⟩)))
          hsr.symm,hs.2⟩
      · intro h
        obtain ⟨x,hx,hl⟩ := exists_lt_of_csInf_lt hne h.1
        rcases hx with rfl|hx
        · exact False.elim (not_lt.mpr hs.2 hl)
        exact hx.2.trans (hg hl.le)
    dsimp only [slice]
    by_cases h : s ∈ Ioc r Real.pi
    · rw [indicator_of_mem h,indicator_of_mem (hx.mpr h)]
    · rw [indicator_of_not_mem h,indicator_of_not_mem (fun u => h (hx.mp u))]
  unfold layer
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioc]
  unfold Sector.μ
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hr0)]
  unfold F tail
  rw [integral_const_mul,intervalIntegral.integral_of_le hrπ]

theorem layer_eq (m : ℕ) (hg : Monotone G) (t y : ℝ) :
    ∃ r ∈ Icc (0:ℝ) Real.pi, ∀ d, layer m G t d y = weight m y * tail r t y d :=
  ⟨_,layer_cut m hg t y⟩

theorem layer_integral (m : ℕ) (w : Cone L U M κ) (hg : G ∈ strip L U) (ht : 0 ≤ t)
    {d : ℝ} (hd : d ∈ Icc 0 Real.pi) :
    Integrable (layer m G t d) (heightMeasure M) ∧
    potential m G d t = 1/(4*Real.pi) * ∫ y, layer m G t d y ∂heightMeasure M := by
  let ν := phaseMeasure.prod (heightMeasure M)
  let F (p : ℝ × ℝ) := weight m p.2 * kernelW d t p.1 p.2
  have hm : Measurable (fun p : ℝ × ℝ => weight m p.2) := (weight_cont m).measurable.comp measurable_snd
  have hb : ∀ᵐ p ∂ν, ‖weight m p.2‖ ≤ 1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr ?_
    refine ae_of_all _ ?_
    intro _
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
      measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
    exact weight_le _ hy.1.le
  have hi : Integrable F ν := (kernelW_rectangle_integrable hd.1 hd.2 ht w.pos.le).bdd_mul'
    hm.aestronglyMeasurable hb
  have hs : Integrable (slice m G t d) ν :=
    hi.indicator (measurableSet_heightSubgraph (Monotone.measurable hg.2))
  refine ⟨hs.integral_prod_right,?_⟩
  unfold potential
  rw [fixedSubgraph_integral_eq_product (Monotone.measurable hg.2)
    (fun s h => (w.cap hg s h).1) (fun s h => (w.cap hg s h).2.1) F hi]
  exact congrArg (fun u : ℝ => 1/(4*Real.pi)*u) (integral_prod_symm _ hs)

theorem angle (m : ℕ) (w : Cone L U M κ) (hg : G ∈ strip L U) (ht : 0 ≤ t) :
    ContinuousOn (fun d => H m G d t) (Icc 0 Real.pi) ∧
    MonotoneOn (fun d => H m G d t) (Icc 0 Real.pi) := by
  let F := layer m G t
  let ν := heightMeasure M
  let D := Icc (0:ℝ) Real.pi
  have hp := Real.pi_pos.le
  have hi (d : ℝ) (hd : d ∈ D) : Integrable (F d) ν := (layer_integral m w hg ht hd).1
  have ha : ∀ᵐ y ∂ν, Continuous (fun d => F d y) ∧ MonotoneOn (fun d => F d y) D := by
    have hne : ∀ᵐ y ∂ν, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hne,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) M) measurableSet_Ioc] with y hne hy
    obtain ⟨r,hr,he⟩ := layer_eq m hg.2 t y
    obtain ⟨hc,hm⟩ := tail_mono hr hy.1 hne.symm
    simp only [F,he]
    exact ⟨continuous_const.mul hc,fun a ha b hb h => mul_le_mul_of_nonneg_left
      (hm ha hb h) (Real.exp_pos _).le⟩
  have he (d : ℝ) (hd : d ∈ D) :
      H m G d t = 1/(4*Real.pi) * (∫ y, F d y ∂ν) - height m t * flux m G := by
    rw [H,(layer_integral m w hg ht hd).2]
  have hb : ∀ d ∈ D, ∀ᵐ y ∂ν, ‖F d y‖ ≤ |F 0 y| + |F Real.pi y| := by
    intro d hd
    filter_upwards [ha] with y hy
    have hl := hy.2 (left_mem_Icc.mpr hp) hd hd.1
    have hu := hy.2 hd (right_mem_Icc.mpr hp) hd.2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_abs_le (F 0 y),le_abs_self (F Real.pi y),
      abs_nonneg (F 0 y),abs_nonneg (F Real.pi y)]
  have hc := continuousOn_of_dominated (F := F) (fun d hd => (hi d hd).aestronglyMeasurable)
    hb ((hi 0 (left_mem_Icc.mpr hp)).abs.add (hi Real.pi (right_mem_Icc.mpr hp)).abs)
    (ha.mono (fun _ h => h.1.continuousOn))
  refine ⟨((continuousOn_const.mul hc).sub continuousOn_const).congr he,?_⟩
  intro a h₁ b h₂ hab
  dsimp only
  rw [he a h₁,he b h₂]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (integral_mono_ae (hi a h₁) (hi b h₂) (ha.mono fun _ h => h.2 h₁ h₂ hab)) (by positivity)) le_rfl

#print axioms angle
end
end VortexM2.Band
