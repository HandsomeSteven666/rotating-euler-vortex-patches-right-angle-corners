import VortexM2.BoundaryLogFibre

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


def analyticDensity (A : Wall.Poly) (m : ℕ) (d t : ℝ) (Z : ℂ) :=
  (((m:ℝ)/d^2:ℝ):ℂ) * ∑ k ∈ Finset.range m, fibre A m k d t Z

theorem analyticDensity_bound (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) :
    AnalyticAt ℂ (analyticDensity A m d (F d)) Z ∧
    ‖analyticDensity A m d (F d) Z‖ ≤ 2^24/d^2 := by
  have hl := fibre_bound h ht hg hm hd ha
  refine ⟨analyticAt_const.mul (Finset.analyticAt_sum (Finset.range m) (fun k _ => (hl k).1)),?_⟩
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  rw [analyticDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range m)
    (fun k _ => (hl k).2)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div,← mul_assoc,← sq]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
      (by positivity : (0:ℝ) ≤ 2^20)).trans (by norm_num)) (sq_nonneg _)

theorem analyticDensity_real (h : Lens d s x) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (hx : x ∈ Ioc 0 Real.pi) :
    (analyticDensity A m d (F d) x).re = shortDensity m F d x := by
  simp only [analyticDensity,shortDensity,Complex.re_ofReal_mul,Complex.re_sum,
    fibre_real h ht hg hm hd ha hx]

end
end VortexM2.BoundaryLog
