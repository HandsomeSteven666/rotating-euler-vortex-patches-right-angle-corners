import VortexM2.WallBounds
import VortexM2.CandidateMonotonicity
import VortexM2.RecenterGraph
import VortexM2.BandTrace

open Set
namespace VortexM2.Wall
noncomputable section

def base (p : Poly) (d : ℝ) := centerA d * P p (centerZ d)
def bump (w : Pair) (d : ℝ) := min d (cut w) / 5
def L (w : Pair) (d : ℝ) := base w.low (clampPhase d) - bump w (clampPhase d)
def U (w : Pair) (d : ℝ) := base w.high (clampPhase d) + bump w (clampPhase d)

variable {w : Pair} {d x y : ℝ}

theorem evalL (w : Pair) (hd : d ∈ Icc 0 Real.pi) :
    L w d = base w.low d - bump w d := by
  unfold L
  rw [show clampPhase d = ⟨d,hd⟩ from clampPhase_at_interval ⟨d,hd⟩]

theorem evalU (w : Pair) (hd : d ∈ Icc 0 Real.pi) :
    U w d = base w.high d + bump w d := by
  unfold U
  rw [show clampPhase d = ⟨d,hd⟩ from clampPhase_at_interval ⟨d,hd⟩]

theorem base_cont (p : Poly) : ContinuousOn (base p) (Icc 0 Real.pi) := by
  have hc : Continuous (P p) := continuous_iff_continuousAt.mpr fun z =>
    let ⟨_,h,_⟩ := slope p z
    h.continuousAt
  exact (continuous_iff_continuousAt.mpr (fun d => (centerA_deriv d).continuousAt)).continuousOn.mul
    (hc.comp_continuousOn centerZ_continuous_on)

theorem wall_cont (w : Pair) : Continuous (L w) ∧ Continuous (U w) := by
  have hc : Continuous (fun x => bump w (clampPhase x)) :=
    ((continuous_subtype_val.comp clampPhase_continuous).min continuous_const).div_const _
  exact ⟨(((base_cont _).restrict).comp clampPhase_continuous).sub hc,
    (((base_cont _).restrict).comp clampPhase_continuous).add hc⟩

theorem qrange (hd : d ∈ Icc 0 Real.pi) : d/2 ≤ centerA d ∧ centerA d ≤ d := by
  have hp := Real.pi_pos
  have h0 := hd.1
  have hu : d/(2*Real.pi) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hd.2])
  unfold centerA
  exact ⟨by nlinarith, mul_le_of_le_one_right h0 (sub_le_self _ (by positivity))⟩

theorem qmono : MonotoneOn centerA (Icc 0 Real.pi) := by
  intro x hx y hy h
  have hu : x+y ≤ 2*Real.pi := by linarith [hy.2]
  have he : centerA y - centerA x = (y-x)*(1-(x+y)/(2*Real.pi)) := by unfold centerA; ring
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu))

theorem base_deriv (p : Poly) (hd : d ∈ Ioc 0 Real.pi) :
    HasDerivAt (base p) ((1-d/Real.pi)*P (slopePoly p) (centerZ d)) d := by
  have ha : 0 < centerA d := (half_pos hd.1).trans_le (qrange ⟨hd.1.le,hd.2⟩).1
  obtain ⟨v,hv,he⟩ := slope p (centerZ d)
  convert (centerA_deriv d).mul (hv.comp d (centerZ_deriv hd.1 hd.2)) using 1
  rw [he]
  field_simp
  ring

theorem base_gain {p : Poly} (h : ∀ z ∈ Icc (0:ℝ) 1, 2/5 ≤ P (slopePoly p) z)
    (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) (hxy : x ≤ y) :
    (2/5)*(centerA y-centerA x) ≤ base p y-base p x := by
  have hc : Continuous centerA := continuous_iff_continuousAt.mpr fun d => (centerA_deriv d).continuousAt
  have hh : MonotoneOn (fun d => base p d - (2/5)*centerA d) (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((base_cont p).sub (continuousOn_const.mul hc.continuousOn))
    · intro d hd
      rw [interior_Icc] at hd
      exact ((base_deriv p ⟨hd.1,hd.2.le⟩).sub ((centerA_deriv d).const_mul (2/5))).differentiableAt.differentiableWithinAt
    intro d hd
    rw [interior_Icc] at hd
    have hz := centerZ_range hd.1 hd.2.le
    rw [((base_deriv p ⟨hd.1,hd.2.le⟩).sub ((centerA_deriv d).const_mul (2/5))).deriv]
    have hp := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hd.2.le)
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (h _ ⟨hz.1.le,hz.2⟩))]
  have ht := hh hx hy hxy
  dsimp only at ht
  linarith

theorem bump_gain (hw : Bounds w) (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) (h : x ≤ y) :
    0 ≤ bump w y - bump w x ∧ bump w y - bump w x ≤ (2/5)*(centerA y-centerA x) := by
  unfold bump
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right (min_le_min_right _ h) (by norm_num)),?_⟩
  by_cases h0 : cut w ≤ x
  · rw [min_eq_right h0,min_eq_right (h0.trans h)]
    linarith [qmono hx hy h]
  let t := min y (cut w)
  have hxt : x ≤ t := le_min h (le_of_not_ge h0)
  have ht : t ∈ Icc 0 Real.pi := ⟨hx.1.trans hxt,(min_le_left _ _).trans hy.2⟩
  have ht' : t ≤ 1/1000 := (min_le_right _ _).trans hw.range.2
  have hl : (t-x)/2 ≤ centerA t - centerA x := by
    have hh : (x+t)/(2*Real.pi) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
    rw [show centerA t - centerA x = (t-x)*(1-(x+t)/(2*Real.pi)) by unfold centerA; ring]
    nlinarith
  rw [min_eq_left (le_of_not_ge h0)]
  change t/5-x/5 ≤ _
  linarith [qmono ht hy (min_le_left _ _)]

theorem mono (hw : Bounds w) : Monotone (L w) ∧ Monotone (U w) := by
  have f (x y : ℝ) (h : x ≤ y) : (clampPhase x:ℝ) ≤ clampPhase y :=
    max_le_max le_rfl (min_le_min le_rfl h)
  constructor
  · intro x y h
    unfold L
    have a := (clampPhase x).2
    have b := (clampPhase y).2
    linarith only [base_gain hw.dl a b (f _ _ h),(bump_gain hw a b (f _ _ h)).2]
  · intro x y h
    unfold U
    have a := (clampPhase x).2
    have b := (clampPhase y).2
    linarith only [base_gain hw.du a b (f _ _ h),(bump_gain hw a b (f _ _ h)).1,qmono a b (f _ _ h)]

#print axioms mono
end
end VortexM2.Wall
