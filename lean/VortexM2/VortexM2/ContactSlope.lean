import VortexM2.MixedContact

open Set MeasureTheory
namespace VortexM2.Cell
open Band Sector Source
noncomputable section
variable {m : ℕ} {a c d t x y : ℝ} {G : ℝ → ℝ}
/-- A contact score, normalized by d², on a fixed pair of walls. -/
def score (m : ℕ) (up : Bool) (d : ℝ) :=
  let t := if up then top m d else bot m d
  let f := test m d t (height m t)
  ((if up then -block (8/5) (top m) f else block (8/5) (bot m) f)
    - ribbon (8/5) (bot m) (top m) f)/(4*Real.pi*d^2)

theorem score_signs (hd : d ∈ Ioc 0 Real.pi)
    (hl : 0 < score m false d) (hu : 0 < score m true d) : Signs m d := by
  intro G hg
  have hd0 : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  have hp : 0 < 4*Real.pi*d^2 := by have := hd.1; positivity
  have he (t : ℝ) : H m G d t =
      1/(4*Real.pi)*block (8/5) G (test m d t (height m t)) :=
    real_test m hg.2.measurable ((walls m).cap hg) hd0 _ _
  have hh (t : ℝ) := compare (test_int m (8/5) t (height m t) hd0) hg.1.1 hg.1.2
  simp only [score,Bool.false_eq_true,if_true,if_false,lt_div_iff₀ hp,zero_mul] at hl hu
  rw [he,he]
  constructor
  · exact mul_pos (by positivity) (hl.trans_le (hh _).1)
  exact mul_neg_of_pos_of_neg (by positivity)
    ((hh _).2.trans_lt (by linarith only [hu]))

/-- Subdividing is permitted at nondifferentiable wall knots. -/
def Window (f : ℝ → ℝ) (a c : ℝ) :=
  ∃ x ∈ Icc a c, ∃ q M : ℝ, 0 ≤ M ∧ q ≤ f x ∧
    0 < q - M * max (Real.log (x/a)) (Real.log (c/x)) ∧
    ContinuousOn f (Icc a c) ∧
    ∀ y ∈ Ioo a c, ∃ v, HasDerivAt f v y ∧ |y*v| ≤ M

theorem window_ok {f : ℝ → ℝ} (ha : 0 < a) (e : Window f a c) :
    ∀ d ∈ Icc a c, 0 < f d := by
  obtain ⟨x,hx,q,M,hM,hq,ht,hc,hv⟩ := e
  have hp (u : ℝ) (hu : u ∈ Icc a c) := ha.trans_le hu.1
  have hg : ContinuousOn (fun y => M * Real.log y) (Icc a c) :=
    continuousOn_const.mul (Real.continuousOn_log.mono (fun u hu => (hp u hu).ne'))
  have hl (u : ℝ) (hu : u ∈ interior (Icc a c)) :
      HasDerivAt (fun y => M * Real.log y) (M * u⁻¹) u :=
    (Real.hasDerivAt_log (hp u (interior_subset hu)).ne').const_mul M
  have hd (y : ℝ) (hy : y ∈ interior (Icc a c)) :
      ∃ v, HasDerivAt f v y ∧ 0 ≤ M*y⁻¹+v ∧ 0 ≤ M*y⁻¹-v := by
    obtain ⟨v,hv',hm⟩ := hv y (by rwa [interior_Icc] at hy)
    have hy' := hp y (interior_subset hy)
    rw [abs_le] at hm
    refine ⟨v,hv',?_⟩
    rw [← div_eq_mul_inv,sub_nonneg,le_div_iff₀ hy',← neg_le_iff_add_nonneg',
      ← neg_div,div_le_iff₀ hy']
    constructor <;> linarith
  have hi : MonotoneOn (fun y => M*Real.log y + f y) (Icc a c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.add hc)
    · intro y hy
      obtain ⟨_,h,_⟩ := hd y hy
      exact ((hl y hy).add h).differentiableAt.differentiableWithinAt
    intro y hy
    obtain ⟨_,h,h1,_⟩ := hd y hy
    rwa [((hl y hy).add h).deriv]
  have hj : MonotoneOn (fun y => M*Real.log y - f y) (Icc a c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.sub hc)
    · intro y hy
      obtain ⟨_,h,_⟩ := hd y hy
      exact ((hl y hy).sub h).differentiableAt.differentiableWithinAt
    intro y hy
    obtain ⟨_,h,_,h2⟩ := hd y hy
    rwa [((hl y hy).sub h).deriv]
  apply deriv_cell_log_enclosure ha hx.1 hx.2 hM hq _ ht
  intro y hy
  rw [Real.log_div (hp y hy).ne' (hp x hx).ne',abs_le]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hp _ hx) h))]
    have hi' : M*Real.log x+f x ≤ M*Real.log y+f y := hi hx hy h
    have hj' : M*Real.log x-f x ≤ M*Real.log y-f y := hj hx hy h
    constructor <;> linarith only [hi',hj']
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hp _ hy) h))]
  have hi' : M*Real.log y+f y ≤ M*Real.log x+f x := hi hy hx h
  have hj' : M*Real.log y-f y ≤ M*Real.log x-f x := hj hy hx h
  constructor <;> linarith only [hi',hj']

#print axioms window_ok

end
end VortexM2.Cell
