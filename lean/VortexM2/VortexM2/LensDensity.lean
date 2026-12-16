import VortexM2.LensFibre

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Moments (mid)
open BoundaryLog
variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
include ht hg

theorem normalized_bound (hW : BoundaryLog.Lens d s Z) (hs : s ≤ 96*d)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^24)
    (ha : 1/2^300 ≤ d/2^100) :
    AnalyticAt ℂ (analyticDensity A m d (F d)) Z ∧
    ‖analyticDensity A m d (F d) Z‖ ≤ 2^28/d := by
  refine ⟨(analyticDensity_bound hW ht hg hm hd ha).1,?_⟩
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  rw [analyticDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range m)
    (fun k hk => fibre_linear ht hg hW hs hm hd hl ha (Finset.mem_range.mp hk)))
      (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div,← mul_assoc,← sq]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) (by positivity : (0:ℝ) ≤ 2^24*d))
    (sq_nonneg d)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [sq_nonneg d]

theorem small_disc (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (hl : d ≤ 1/2^24) (ha : 1/2^300 ≤ d/2^100)
    (hh : 0 < h) (hs : ∀ x ∈ Icc a (a+h), Retained d x)
    (hc : mid a h ≤ top d) (hw : 34*h ≤ room d (mid a h)) :
    Disc (shortDensity m F d) a h (13/4) (2^28/d) := by
  have hx := hc.trans (min_le_left _ _)
  have hb : mid a h ≤ 1/8 := by linarith only [hx,hl]
  have he (Z : ℂ) (hz : ‖Z-mid a h‖ ≤ h*((13/4+1)/4)) :
      BoundaryLog.Lens d (mid a h) Z := by
    refine ⟨hs _ (midpoint hh.le),?_⟩
    rw [aperture,if_pos hb]
    linarith only [hw,hz]
  exact ⟨analyticDensity A m d (F d),
    fun Z hz => normalized_bound ht hg (he Z hz) hx hm hd hl ha,
    fun x h' => analyticDensity_real (he x (real_distance h' (by norm_num) hh.le)) ht hg hm
      hd ha (hs x h').phase⟩

omit ht hg in
theorem density_budget (hd : 0 < d) :
    8/(13/4)^64*(2^28/d) ≤ densityCost d := by
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8:ℝ)/(13/4)^64*2^28*96 := by field_simp; ring
    _ ≤ _ := by norm_num [ruleCost]

end
end VortexM2.Lens
