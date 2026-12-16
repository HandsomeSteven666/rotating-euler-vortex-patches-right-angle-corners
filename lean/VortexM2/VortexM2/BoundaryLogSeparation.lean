import VortexM2.BoundaryLogChord

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

theorem span (hc : ‖c‖ = 1) (m : ℕ) :
    ‖1-c^m‖ ≤ m*‖1-c‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,show 1-c^m*c = (1-c^m) + c^m*(1-c) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hc,one_pow,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem separation (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (k : ℕ) (hx : 0 ≤ x) :
    s/(4*m) ≤ ‖(x:ℂ)-polarUnit (Orbit.angle m k s)‖ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c := polarUnit (Orbit.angle m k s)
  have hc : ‖c‖ = 1 := polarUnit_norm _
  have he : c^m = polarUnit s := by
    rw [show c = polarUnit (Orbit.angle m k s) from rfl,polarUnit_pow,Orbit.angle,
      mul_div_cancel₀ _ hp.ne',add_comm, mul_comm (2*Real.pi)]
    apply Complex.ext <;> simp [polarUnit,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  have hb := span hc m
  rw [he] at hb
  have ha := abs_norm_sub_norm_le (x:ℂ) c
  rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at ha
  have ht := dist_triangle (1:ℂ) (x:ℂ) c
  simp only [dist_eq_norm_sub] at ht
  rw [show ‖(1:ℂ)-(x:ℂ)‖ = |x-1| by
    rw [norm_sub_rev,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]] at ht
  have hk : ‖1-c‖ ≤ 2*‖(x:ℂ)-c‖ := by linarith only [ha,ht]
  rw [div_le_iff₀ (by positivity)]
  change s ≤ ‖(x:ℂ)-c‖*(4*m)
  linarith only [chord_lower hs,hb,mul_le_mul_of_nonneg_left hk hp.le]

end
end VortexM2.BoundaryLog
