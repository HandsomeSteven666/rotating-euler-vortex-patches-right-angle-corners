import VortexM2.BoundaryLogModePair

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


def sampledMoment (m : ℕ) (F : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  if p : 1/2^200 ≤ h ∧ h ≤ Real.pi then
    pairedGrid p.1 p.2 (fun s => modes m F h s j)
  else 0

theorem sample_moment_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hh : 1/2^200 ≤ h) (hj : j ≤ 30) :
    |moment m F h j - sampledMoment m F h j| ≤ 4*modeUnit := by
  rw [sampledMoment]
  split
  · rename_i hp
    exact paired_error ht hg hm hp.1 hp.2 hj
  rename_i hp
  have hc : Real.pi ≤ h := le_of_not_ge (fun hu => hp ⟨hh,hu⟩)
  rw [moment_end _ _ hc,sub_self,abs_zero]
  unfold modeUnit
  positivity

theorem mode_coef {i : ℕ} (hi : 1 ≤ i) (hu : ‖unitStep g u‖ ≤ 1/4) :
    ‖term g u i‖ ≤ 1 := by
  have hp : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  rw [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,
    Complex.norm_natCast]
  exact (div_le_self (by positivity) hp).trans (pow_le_one₀ (norm_nonneg _) (hu.trans (by norm_num)))

theorem unit_square (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*t) :
    ‖1-u^2‖ ≤ 12*t := by
  rw [show 1-u^2 = (1-u)*(1+u) by ring,norm_mul]
  have hh : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one];linarith only [hu])
  exact (mul_le_mul hv hh (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq (by ring)

end
end VortexM2.BoundaryLog
