import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog

def root (m k : ℕ) := turn m k 0 0

theorem root_eq (m k : ℕ) : root m k = polarUnit (Orbit.angle m k 0) := by
  simp [root,turn_split,Primitive.rad]

theorem root_norm (m k : ℕ) : ‖root m k‖ = 1 := by
  rw [root_eq,polarUnit_norm]

theorem re_nonpos (x : ℝ) (hx : x ∈ Icc (Real.pi/2) (3*Real.pi/2)) :
    Real.cos x ≤ 0 := by
  have he (s : ℝ) (h : Real.pi/2 ≤ s) (hb : s ≤ Real.pi) : Real.cos s ≤ 0 := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hb h
    rwa [Real.cos_pi_div_two] at hh
  rcases le_total x Real.pi with h|h
  · exact he x hx.1 h
  rw [← Real.cos_two_pi_sub x]
  exact he _ (by linarith only [hx.2]) (by linarith only [h])

theorem root_cases (hm : m ∈ Icc 2 3) (hk : k < m) :
    root m k = 1 ∨ (root m k).re ≤ 0 := by
  rw [root_eq]
  by_cases he : k = 0
  · left
    subst k
    apply Complex.ext <;> simp [polarUnit,Orbit.angle]
  right
  change Real.cos (Orbit.angle m k 0) ≤ 0
  apply re_nonpos
  obtain ⟨ha,hb⟩ := hm
  have hp : 1 ≤ k := by omega
  have hu : 4*k ≤ 3*m := by omega
  have hl : m ≤ 4*k := by omega
  have h1 : (4:ℝ)*k ≤ 3*m := by exact_mod_cast hu
  have h2 : (m:ℝ) ≤ 4*k := by exact_mod_cast hl
  rw [Orbit.angle,add_zero]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

theorem log_diff (hx : 1/2 ≤ X.re) (hy : 1/2 ≤ Y.re) :
    ‖Complex.log X-Complex.log Y‖ ≤ 2*‖X-Y‖ := by
  have ht (z : ℂ) (hz : (1:ℝ)/2 ≤ z.re) : z ∈ Complex.slitPlane :=
    Or.inl (by linarith only [hz])
  have hu (z : ℂ) (hz : (1:ℝ)/2 ≤ z.re) : ‖z⁻¹‖ ≤ 2 := by
    have hp := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [norm_inv,← one_div,div_le_iff₀ (by linarith only [hp])]
    linarith only [hp]
  exact (convex_halfSpace_re_ge (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (Complex.hasDerivAt_log (ht z hz)).hasDerivWithinAt)
    (fun z hz => hu z hz) hy hx

end
end VortexM2.Lens
