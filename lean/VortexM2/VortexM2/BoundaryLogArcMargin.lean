import VortexM2.BoundaryLogCompact

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def Away (a x : ℝ) : Prop := a ≤ |x| ∧ |x| ≤ 2*Real.pi-a

theorem arc_lower (ha : 0 < a) (hx : Away a x) :
    a/2 ≤ ‖1-polarUnit x‖ := by
  let w := min |x| (2*Real.pi-|x|)
  have hl : a ≤ w := le_min hx.1 (by linarith only [hx.2])
  have hw : w ≤ Real.pi := by
    unfold w
    exact min_le_iff.mpr ((le_total |x| Real.pi).imp_right (fun h => by linarith only [h]))
  have he : Real.cos w = Real.cos x := by
    unfold w
    rcases le_total |x| (2*Real.pi-|x|) with hh|hh
    · rw [min_eq_left hh,Real.cos_abs]
    rw [min_eq_right hh,Real.cos_two_pi_sub,Real.cos_abs]
  refine (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans
    ((chord_lower ⟨ha.trans_le hl,hw⟩).trans ?_)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [chord,chord,he]

theorem segment_gap (hc : ‖c‖ = 1) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    b*‖1-c‖ ≤ 2*‖(r:ℂ)-b*c‖ := by
  have haa := abs_norm_sub_norm_le (r:ℂ) ((b:ℂ)*c)
  rw [norm_mul,hc,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_of_nonneg hb] at haa
  have ht := dist_triangle (b:ℂ) (r:ℂ) (b*c)
  simp only [dist_eq_norm_sub] at ht
  have he : ‖(b:ℂ)-(r:ℂ)‖ = |r-b| := by
    rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [he,← show (b:ℂ)*(1-c) = (b:ℂ)-b*c by ring,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hb] at ht
  linarith only [haa,ht]

theorem orbit_gap (hm : 1 ≤ m) (ha : 0 < a) (hx : Away a x)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (k : ℕ) :
    a*b/(4*m) ≤ ‖(r:ℂ)-b*polarUnit (Orbit.angle m k x)‖ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c := polarUnit (Orbit.angle m k x)
  have hc : ‖c‖ = 1 := polarUnit_norm _
  have he : c^m = polarUnit x := by
    rw [show c = polarUnit (Orbit.angle m k x) from rfl,polarUnit_pow,Orbit.angle,
      mul_div_cancel₀ _ hp.ne',add_comm,mul_comm (2*Real.pi)]
    apply Complex.ext <;> simp [polarUnit,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  have hu := span hc m
  rw [he] at hu
  rw [div_le_iff₀ (by positivity)]
  change a*b ≤ ‖(r:ℂ)-b*c‖*(4*m)
  linarith only [mul_le_mul_of_nonneg_left ((arc_lower ha hx).trans hu) hb,
    mul_le_mul_of_nonneg_left (segment_gap hc hb hr) hp.le]

end
end VortexM2.BoundaryLog
