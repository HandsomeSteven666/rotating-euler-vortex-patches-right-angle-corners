import VortexM2.BoundaryLogAnalyticDensity

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


open Moments (mid)

def Width (d a h : ℝ) : Prop :=
  ∃ R : ℝ, 2 ≤ R ∧ 2*aperture (mid a h)*(h*((R+1)/4)) ≤ room d (mid a h) ∧
    8/R^64*(2^24/d^2) ≤ densityCost d

theorem width32 (ha : 1/2^300 ≤ d/2^100) (hh : 0 ≤ h)
    (hw : 2112*h ≤ room d (mid a h)) : Width d a h := by
  refine ⟨32,by norm_num,?_,disc_budget ha⟩
  linarith only [hw,mul_le_mul_of_nonneg_right (aperture_range (mid a h)).2 hh]

theorem midpoint (hh : 0 ≤ h) : mid a h ∈ Icc a (a+h) := by
  unfold mid
  constructor <;> linarith only [hh]

theorem real_distance (hx : x ∈ Icc a (a+h)) (hr : 2 ≤ R) (hh : 0 ≤ h) :
    ‖(x:ℂ)-mid a h‖ ≤ h*((R+1)/4) := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le,mid]
  constructor <;> linarith only [hx.1,hx.2,hh,mul_le_mul_of_nonneg_left hr hh]

theorem density_disc (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100)
    (hh : 0 ≤ h) (hs : ∀ x ∈ Icc a (a+h), Retained d x)
    (hr : 2 ≤ R) (hw : 2*aperture (mid a h)*(h*((R+1)/4)) ≤ room d (mid a h)) :
    Disc (shortDensity m F d) a h R (2^24/d^2) := by
  have hl (W : ℂ) (hW : ‖W-mid a h‖ ≤ h*((R+1)/4)) : Lens d (mid a h) W := by
    have hp : 0 < aperture (mid a h) := by linarith only [(aperture_range (mid a h)).1]
    exact ⟨hs _ (midpoint hh), (mul_le_mul_of_nonneg_left hW (by positivity)).trans hw⟩
  exact ⟨analyticDensity A m d (F d),fun Z hz => analyticDensity_bound (hl Z hz) ht hg hm hd ha,
    fun x hx => analyticDensity_real (hl x (real_distance hx hr hh)) ht hg hm hd ha (hs x hx).phase⟩

end
end VortexM2.BoundaryLog
