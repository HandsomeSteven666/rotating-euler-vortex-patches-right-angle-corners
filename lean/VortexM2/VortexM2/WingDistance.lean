import VortexM2.BoundaryLogPure

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

theorem cosine (hx : x ∈ Icc (Real.pi/3) (5*Real.pi/3)) :
    Real.cos x ≤ 1/2 := by
  have he (s : ℝ) (h : Real.pi/3 ≤ s) (hb : s ≤ Real.pi) : Real.cos s ≤ 1/2 := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hb h
    rwa [Real.cos_pi_div_three] at hh
  rcases le_total x Real.pi with h|h
  · exact he x hx.1 h
  rw [← Real.cos_two_pi_sub x]
  exact he _ (by linarith only [hx.2]) (by linarith only [h])

theorem other (hm : m ∈ Icc 2 3) (hk : k < m) (hn : k ≠ 0) (hs : s ∈ Ioc 0 Real.pi) :
    (polarUnit (Orbit.angle m k s)).re ≤ 1/2 := by
  apply cosine
  obtain ⟨ha,hb⟩ := hm
  have h₁ : (m:ℝ) ≤ 6*k := by exact_mod_cast (show m ≤ 6*k by omega)
  have h₂ : 6*(k:ℝ)+3 ≤ 5*m := by exact_mod_cast (show 6*k+3 ≤ 5*m by omega)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [Orbit.angle,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le,hs.1],
    by linarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le,hs.2]⟩

theorem gap (hc : ‖c‖ = 1) (he : c.re ≤ 1/2) (hx : 0 ≤ x) :
    3/4 ≤ ‖(x:ℂ)-c‖ := by
  have h := norm_sq c 0
  rw [Complex.ofReal_zero,zero_sub,norm_neg,hc] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq]
  linarith only [h,sq_nonneg (x-1/2),mul_le_mul_of_nonneg_left he hx]

theorem small (hc : ‖c‖ = 1) (he : c.re ≤ 1/2) (hu : ‖1-u‖ ≤ 3*d) (hr : 0 ≤ r)
    (hd : d ≤ 1/16) : Small u c r ∧ ‖ratio u c r‖ ≤ 4*d := by
  have hh := gap hc he hr
  have hp : 0 ≤ d := by linarith only [hu,norm_nonneg (1-u)]
  constructor
  · apply supported hr (by norm_num : (0:ℝ) < 3/4) (fun _ hx => gap hc he hx)
    rw [norm_mul,hc,mul_one]
    linarith only [hu,hd]
  rw [ratio,norm_div,norm_mul,hc,mul_one,div_le_iff₀ (by linarith only [hh])]
  linarith only [hu,mul_le_mul_of_nonneg_left hh hp]

end
end VortexM2.Wing
