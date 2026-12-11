import VortexM2.CertifiedNewtonInterface

namespace VortexM2
local notation "E" => WeightedBanach

theorem newtonDerivative_bounded_below (A D : E →L[ℝ] E) {q : ℝ}
    (hq : ‖newtonDerivative A D‖ ≤ q) (y : E) :
    (1-q)*‖y‖ ≤ ‖A‖*‖D y‖ := by
  let T := newtonDerivative A D
  have hsplit : y = T y + A (D y) := by simp [T,newtonDerivative]
  have ht : ‖T y‖ ≤ q*‖y‖ :=
    (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have hadd : ‖y‖ ≤ ‖T y‖ + ‖A (D y)‖ := by
    calc
      ‖y‖ = ‖T y + A (D y)‖ := congrArg norm hsplit
      _ ≤ _ := norm_add_le _ _
  have hy := A.le_opNorm (D y)
  rw [sub_mul,one_mul]
  linarith

open Filter
open scoped Topology

theorem no_approximate_unit_kernel_of_contraction (A D : E →L[ℝ] E) {q : ℝ}
    (hq : ‖newtonDerivative A D‖ ≤ q) (hql : q < 1) (b : ℕ → E)
    (hb : ∀ n, ‖b n‖ = 1) (hD : Tendsto (fun n => D (b n)) atTop (𝓝 0)) :
    False := by
  have h0 : Tendsto (fun n => ‖A‖ * ‖D (b n)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using hD.norm.const_mul ‖A‖
  obtain ⟨n,hn⟩ := (h0.eventually_lt_const (sub_pos.mpr hql)).exists
  have hh := newtonDerivative_bounded_below A D hq (b n)
  rw [hb n,mul_one] at hh
  exact (not_lt_of_ge hh) hn

#print axioms newtonDerivative_bounded_below
#print axioms no_approximate_unit_kernel_of_contraction
end VortexM2
