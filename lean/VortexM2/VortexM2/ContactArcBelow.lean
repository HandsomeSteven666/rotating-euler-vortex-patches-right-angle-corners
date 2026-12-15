import VortexM2.ContactArcPayment
import VortexM2.ContactArcFrontIntegral
import VortexM2.EdgeBelow

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem profit_arc (hd : d ∈ Arc.Inner) (ht : smallT d t) :
    Integrable (minor d t) (heightMeasure (8/5)) ∧
    0 < ∫ y, minor d t y ∂heightMeasure (8/5) := by
  have hp := hd.1
  have hu := hd.2
  have ht' := short_height hd ht
  obtain ⟨hi,ha⟩ := payment_int hd
  obtain ⟨hj,hb⟩ := front_integral (t := t) ⟨ht'.1,by linarith [ht'.2]⟩
  have hk : Integrable (fun _ : ℝ => 7*d^3) (heightMeasure (8/5)) :=
    (continuous_const.intervalIntegrable _ _).1
  have he : (∫ _ : ℝ, 7*d^3 ∂heightMeasure (8/5)) = 8/5*(7*d^3) := by
    rw [heightMeasure,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 8/5),
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hl : Integrable (fun y => payment d y + frontBound t y) (heightMeasure (8/5)) := hi.add hj
  refine ⟨hl.sub hk,?_⟩
  unfold minor
  rw [integral_sub hl hk,integral_add hi hj,he]
  linarith only [ha,hb,pow_le_pow_left₀ ht'.1.le ht.2 2,
    mul_le_mul_of_nonneg_right hu (sq_nonneg d),sq_pos_of_pos hp]

theorem below_arc (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : smallT d t) : 0 < H m G d t := by
  obtain ⟨hi,he⟩ := Wedge.balance (Arc.phase hd) hg.2 ((Cell.walls m).cap hg) m t
  obtain ⟨hj,hj'⟩ := profit_arc hd ht
  have hp := hj'.trans_le (integral_mono_ae hj hi (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact minor_le hm hg hd ht hy'.1 hy))
  have hn : 0 ≤ t-height m t := by
    rw [height,weight,neg_mul]
    exact (hb_linear_gap_bounds (Vertical.rate_pos (by omega : 1 ≤ m)) (short_height hd ht).1).1
  rw [he] at hp
  exact (mul_nonneg hn (Flow.all_profiles hm hu hg).1.le).trans_lt
    (sub_pos.mp (pos_of_mul_pos_right hp (by positivity)))

#print axioms below_arc

end
end VortexM2.ContactArc
