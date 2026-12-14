import VortexM2.BandAngle
import VortexM2.UniformEnvelope

/-! An alternative to the inverse height-quotient map. Step in the direction
of exp(b t) H. Its vertical derivative is just -exp(b t) B. A single bound
for the boundary integral makes the step order preserving in both variables. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Band
open Sector
noncomputable section

def bound (m : ℕ) (M : ℝ) := Real.exp (2/(m:ℝ)*M) * (1/(4*Real.pi) * |uniformWEnvelope M|)
def scaled (m : ℕ) (G : ℝ → ℝ) (d t : ℝ) := Real.exp (2/(m:ℝ)*t) * H m G d t
def step (m : ℕ) (M : ℝ) (G : ℝ → ℝ) (d t : ℝ) := t + scaled m G d t / (1 + bound m M)

variable {L U G : ℝ → ℝ} {M κ d t : ℝ} {m : ℕ}

theorem positive (m : ℕ) (M : ℝ) : 0 < 1 + bound m M := by unfold bound; positivity

theorem b_bound (m : ℕ) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hd : d ∈ Icc 0 Real.pi) (ht : t ∈ Ioc 0 M) :
    |boundary m G d t| ≤ 1/(4*Real.pi)*|uniformWEnvelope M| := by
  have hi := kernelWEnvelope_intervalIntegrable d t M
  have hu := kernelWEnvelope_integral_uniform hd ht.1.le ht.2
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hu
  rw [boundary,abs_mul,abs_of_pos (by positivity : 0 < 1/(4*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (hu.trans (le_abs_self _))
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.1
  filter_upwards [regular_ae d] with s hs
  obtain ⟨ha,hb,_⟩ := w.cap hg s hs.1
  exact hw hd hs (abs_of_pos ht.1).le ha hb

theorem scaled_deriv (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hd : d ∈ Icc 0 Real.pi) (ht : 0 < t) :
    HasDerivAt (scaled m G d) (-(Real.exp (2/(m:ℝ)*t)*boundary m G d t)) t := by
  have hh := height_deriv hm hd ht (Monotone.measurable hg.2) (w.cap hg)
  convert (((hasDerivAt_id' t).const_mul (2/(m:ℝ))).exp).mul hh using 1
  ring

theorem scaled_lip (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hd : d ∈ Icc 0 Real.pi) {u : ℝ} (ht : t ∈ Ioc 0 M) (hu : u ∈ Ioc 0 M) :
    |scaled m G d u - scaled m G d t| ≤ bound m M * |u-t| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := scaled m G d) (fun x hx => (scaled_deriv hm w hg hd hx.1).hasDerivWithinAt)
      ?_ (convex_Ioc 0 M) ht hu
  intro x hx
  rw [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by positivity)))
    (b_bound m w hg hd hx) (abs_nonneg _) (Real.exp_pos _).le

theorem step_mono (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hd : d ∈ Icc 0 Real.pi) : MonotoneOn (step m M G d) (Ioc 0 M) := by
  intro x hx y hy he
  have h := scaled_lip hm w hg hd hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_le] at h
  unfold step
  have hb := positive m M
  field_simp
  apply div_le_div_of_nonneg_right _ hb.le
  linarith [h.1]

theorem step_angle (m : ℕ) (w : Cone L U M κ) (hg : G ∈ strip L U) (ht : 0 ≤ t) :
    MonotoneOn (fun d => step m M G d t) (Icc 0 Real.pi) := by
  intro a ha b hb he
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((angle m w hg ht).2 ha hb he) (Real.exp_pos _).le) (positive _ _).le)

theorem interior_height (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hd : d ∈ Ioc 0 Real.pi) : G d ∈ Ioc 0 M :=
  ⟨(w.lower d hd).trans_le (hg.1.1 d),(w.cap hg d hd).2.1⟩

theorem step_cont (hm : 1 ≤ m) (w : Cone L U M κ) (hd : d ∈ Ioc 0 Real.pi) :
    ContinuousOn (fun g => step m M g d (g d)) (strip L U) := by
  unfold step
  refine (continuous_apply d).continuousOn.add (ContinuousOn.div_const ?_ _)
  intro G hg
  have hd' : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  have ht := interior_height w hg hd
  have hi : ContinuousOn (fun g => scaled m g d (G d)) (strip L U) :=
    continuousOn_const.mul (continuous_H hm w hd' ht.1.le)
  let X (g : ℝ → ℝ) := scaled m g d (g d) - scaled m g d (G d)
  have he : Tendsto X (𝓝[strip L U] G) (𝓝 0) := by
    have hn : Tendsto (fun g : ℝ → ℝ => bound m M * |g d - G d|) (𝓝[strip L U] G) (𝓝 0) := by
      have hh := ((continuous_apply d (π := fun _ : ℝ => ℝ)).sub
        (continuous_const (y := G d))).abs
      simpa only [sub_self,abs_zero,mul_zero] using
        (continuous_const (y := bound m M) |>.mul hh).continuousWithinAt
          (x := G) (s := strip L U) |>.tendsto
    apply squeeze_zero_norm' _ hn
    filter_upwards [self_mem_nhdsWithin] with g h
    exact scaled_lip hm w h hd' ht (interior_height w h hd)
  have hh := he.add (hi G hg).tendsto
  simp only [X,sub_add_cancel,zero_add] at hh
  exact hh

/-- Only the positive part of the phase interval requires a height step. -/
def clipped (m : ℕ) (M : ℝ) (G : ℝ → ℝ) (d : ℝ) :=
  let x : ℝ := clampPhase d
  if x = 0 then 0 else max 0 (step m M G x (G x))

def update (m : ℕ) (M : ℝ) (L U G : ℝ → ℝ) (d : ℝ) :=
  min (U d) (max (L d) (clipped m M G d))

theorem update_cont (hm : 1 ≤ m) (w : Cone L U M κ) :
    ContinuousOn (update m M L U) (strip L U) := by
  apply continuousOn_pi.mpr
  intro d
  unfold update
  refine ContinuousOn.inf (continuousOn_const (c := U d))
    (ContinuousOn.sup (continuousOn_const (c := L d)) ?_)
  by_cases h : (clampPhase d:ℝ) = 0
  · simp only [clipped,h,if_true]; exact continuousOn_const
  simp only [clipped,if_neg h]
  exact (continuousOn_const (c := (0:ℝ))).sup (step_cont hm w
    ⟨lt_of_le_of_ne (clampPhase d).2.1 (Ne.symm h),(clampPhase d).2.2⟩)

theorem update_maps (hm : 1 ≤ m) (w : Cone L U M κ) :
    MapsTo (update m M L U) (strip L U) (strip L U) := by
  intro G hg
  refine ⟨⟨fun d => le_min (w.order _) (le_max_left _ _),fun d => min_le_left _ _⟩,?_⟩
  intro a b hab
  apply min_le_min (w.Umono hab)
  apply max_le_max (w.Lmono hab)
  have he : (clampPhase a:ℝ) ≤ clampPhase b := max_le_max le_rfl (min_le_min le_rfl hab)
  unfold clipped
  dsimp only
  split
  · split
    · exact le_rfl
    · exact le_max_left _ _
  rename_i h
  have ha : (clampPhase a:ℝ) ∈ Ioc 0 Real.pi :=
    ⟨lt_of_le_of_ne (clampPhase a).2.1 (Ne.symm h),(clampPhase a).2.2⟩
  have hb : (clampPhase b:ℝ) ∈ Ioc 0 Real.pi := ⟨ha.1.trans_le he,(clampPhase b).2.2⟩
  rw [if_neg hb.1.ne']
  apply max_le_max le_rfl
  have ht := interior_height w hg ha
  exact ((step_angle m w hg ht.1.le) (clampPhase a).2 (clampPhase b).2 he).trans
    (step_mono hm w hg (clampPhase b).2 ht (interior_height w hg hb) (hg.2 he))

#print axioms update_cont
#print axioms update_maps
end
end VortexM2.Band
