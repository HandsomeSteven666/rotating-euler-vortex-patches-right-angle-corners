import VortexM2.BoundaryLogAdvance

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def combine (g : ℝ) (u : ℂ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2*(start g u).re*f 1
  | n+1 => combine g u f n + 2*(lead g u n).re*f n +
    2*(middle g u n).re*f (n+1) + 2*(last g u n).re*f (n+2)

theorem joined (v z : ℂ) :
    (v*z).re + (conj v*z).re = 2*v.re*z.re := by
  rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem far_modes (hg : 0 < g) (hc : (r:ℂ)-c ≠ 0) (u : ℂ) (n : ℕ) :
    farPair n u c r = combine g u (fun j => (mode g c r j).re) n := by
  induction n with
  | zero =>
    rw [farPair,series_zero hg,series_zero hg,combine,Complex.add_re]
    change (start g u * _).re + (start g (conj u)*_).re = _
    rw [(symmetry g u 0).1,joined]
  | succ n ih =>
    obtain ⟨_,h1,h2,h3⟩ := symmetry g u n
    rw [farPair,advance hg hc,advance hg hc,h1,h2,h3,combine,← ih,farPair]
    simp only [Complex.add_re]
    linear_combination joined (lead g u n) (mode g c r n) +
      joined (middle g u n) (mode g c r (n+1)) + joined (last g u n) (mode g c r (n+2))

theorem combine_sum (g : ℝ) (u : ℂ) (f : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range m, combine g u (f k) n) =
      combine g u (fun j => ∑ k ∈ Finset.range m, f k j) n := by
  induction n with
  | zero => simp only [combine,Finset.mul_sum]
  | succ n ih => simp only [combine,Finset.sum_add_distrib,← Finset.mul_sum,ih]

end
end VortexM2.BoundaryLog
