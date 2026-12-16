import VortexM2.BoundaryLogCombine

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

theorem combine_integrable {μ : Measure ℝ} {f : ℝ → ℕ → ℝ}
    (hf : ∀ j, Integrable (fun s => f s j) μ) (g : ℝ) (u : ℂ) (n : ℕ) :
    Integrable (fun s => combine g u (f s) n) μ := by
  induction n with
  | zero =>
    simp only [combine]
    exact (hf 1).const_mul _
  | succ n ih =>
    simp only [combine]
    exact ((ih.add ((hf n).const_mul _)).add ((hf (n+1)).const_mul _)).add ((hf (n+2)).const_mul _)

theorem combine_integral {μ : Measure ℝ} {f : ℝ → ℕ → ℝ}
    (hf : ∀ j, Integrable (fun s => f s j) μ) (g : ℝ) (u : ℂ) (n : ℕ) :
    (∫ s, combine g u (f s) n ∂μ) = combine g u (fun j => ∫ s, f s j ∂μ) n := by
  induction n with
  | zero => simp only [combine,integral_const_mul]
  | succ n ih =>
    have hi := combine_integrable hf g u n
    have ha := (hf n).const_mul (2*(lead g u n).re)
    have hb := (hf (n+1)).const_mul (2*(middle g u n).re)
    have hc := (hf (n+2)).const_mul (2*(last g u n).re)
    simp only [combine]
    have h1 := integral_add ((hi.add ha).add hb) hc
    have h2 := integral_add (hi.add ha) hb
    simp only [Pi.add_apply] at h1 h2
    rw [h1,h2,integral_add hi ha,ih]
    simp only [integral_const_mul]

end
end VortexM2.BoundaryLog
