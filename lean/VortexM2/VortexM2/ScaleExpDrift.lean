import VortexM2.ScaleExpLog

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (gap)
variable {a b : ℝ} {C D : ℤ}

theorem drift_cost (h : Orbit.Ray s a b r (read C) y (read D)) :
    |Orbit.delta (read C) (read D)-read (drift C D)| ≤ 1/2^211 := by
  have hv := (le_abs_self _).trans (Orbit.angle_abs h.cos)
  have hu : gap (read C) (read D) ≤ 5 := by
    have hh : (1-read D)^2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h.arg.2) (sub_le_self _ h.arg.1)
    unfold gap
    linarith only [hh,mul_le_mul_of_nonneg_left hv h.arg.1,h.arg.2]
  have hz := valid h
  have h₁ := scaled_log hz.2 hu (low_eq C D)
  have h₂ := scaled_log (mul_pos two_pos hz.1) (by linarith only [hv]) (high_eq C)
  have he := sub_sub_sub_comm
    (Real.log (gap (read C) (read D)) + Real.log ((scale:ℝ)^2))
    ((Polar.logNat (low C D).toNat:ℝ)/scale)
    (Real.log (2*(1-read C)) + Real.log ((scale:ℝ)^2))
    ((Polar.logNat (high C).toNat:ℝ)/scale)
  rw [add_sub_add_right_eq_sub] at he
  rw [Orbit.delta,show read (drift C D) = (drift C D:ℝ)/scale from rfl,drift,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_div,← he]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

def atan (v w : ℤ) : ℤ :=
  if v < 0 then -(Polar.atan (-v).toNat w.toNat:ℤ) else Polar.atan v.toNat w.toNat

theorem atan_cost (v : ℤ) {w : ℤ} (hw : (0:ℝ) < w) :
    |Real.arctan ((v:ℝ)/w)-read (atan v w)| ≤ 1/2^212 := by
  have hh : 0 < w := by exact_mod_cast hw
  have hp : 0 < w.toNat := by omega
  have hc : (w.toNat:ℝ) = w := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hh.le]
  rw [read,atan]
  split_ifs with h
  · have hv : ((-v).toNat:ℝ) = -(v:ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
    have ht := Polar.atan_error (-v).toNat hp
    rw [hv,hc,neg_div,Real.arctan_neg,neg_sub_left,abs_neg] at ht
    rw [Int.cast_neg,Int.cast_natCast,neg_div,sub_neg_eq_add,add_comm]
    exact ht
  · have hv : (v.toNat:ℝ) = v := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    have ht := Polar.atan_error v.toNat hp
    rw [hc,hv] at ht
    rw [Int.cast_natCast]
    exact ht

end
end VortexM2.ScaleExp
