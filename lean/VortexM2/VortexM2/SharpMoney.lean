import VortexM2.SharpReward
import VortexM2.SharpFlux

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def priceSum (d : ℝ) :=
  94/100*Real.log (endY/start d)+84/100*Real.log ((1/5)/endY)+52/100*Real.log ((1/2)/(1/5))

theorem payment_int (t : ℝ) (hd : d ∈ Span) :
    Integrable (payment d t) (heightMeasure (8/5)) ∧
    margin d t * priceSum d = ∫ y, payment d t y ∂heightMeasure (8/5) := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have he : 0 < endY := by norm_num [endY]
  have ha : start d ≤ endY := by unfold start endY; linarith [hd.2]
  obtain ⟨hi,hh⟩ := crop hp.le ha (by norm_num [endY])
    ((Tip.powers hp he).1.const_mul (94/100*margin d t))
  have hf : (0:ℝ) < 1/5 := by norm_num
  obtain ⟨hj,hk⟩ := crop he.le (by norm_num [endY] : endY ≤ 1/5) (by norm_num)
    ((Tip.powers he hf).1.const_mul (84/100*margin d t))
  have hl : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hn,ho⟩ := crop hf.le (by norm_num : (1:ℝ)/5 ≤ 1/2) (by norm_num)
    ((Tip.powers hf hl).1.const_mul (52/100*margin d t))
  refine ⟨(hi.add hj).add hn,?_⟩
  unfold payment
  erw [integral_add (hi.add hj) hn]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,hh,hk,ho,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hp he,integral_inv_of_pos he hf,integral_inv_of_pos hf hl]
  unfold priceSum
  ring

def profit (d t : ℝ) :=
  margin d t * priceSum d - 4014/1000*t^2 - 56/5*d^3

theorem profit_arc (hd : d ∈ Span) (ht : LowRange d t) :
    Integrable (minor d t) (heightMeasure (8/5)) ∧
    profit d t ≤ ∫ y, minor d t y ∂heightMeasure (8/5) := by
  have hp := hd.1
  have ht' := short_height hd ht
  obtain ⟨hi,ha⟩ := payment_int t hd
  obtain ⟨hj,hb⟩ := front_cost (t := t) ⟨ht'.1,by linarith [ht'.2,hd.2]⟩
  have hk : Integrable (fun _ : ℝ => 7*d^3) (heightMeasure (8/5)) :=
    (continuous_const.intervalIntegrable _ _).1
  have he : (∫ _ : ℝ, 7*d^3 ∂heightMeasure (8/5)) = 8/5*(7*d^3) := by
    rw [heightMeasure,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 8/5),
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hl : Integrable (fun y => payment d t y + frontPart t y) (heightMeasure (8/5)) := hi.add hj
  refine ⟨hl.sub hk,?_⟩
  unfold minor
  rw [integral_sub hl hk,integral_add hi hj,he]
  unfold profit
  linarith only [ha,hb]

theorem lower (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : LowRange d t) :
    margin d t * priceSum d - 3814/1000*t^2 - 56/5*d^3 ≤ 4*Real.pi*H m G d t := by
  obtain ⟨hi,he⟩ := Wedge.balance (phase hd) hg.2 ((Cell.walls m).cap hg) m t
  obtain ⟨hj,hj'⟩ := profit_arc hd ht
  have hp := hj'.trans (integral_mono_ae hj hi (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact minor_le hm hg hd ht hy'.1 hy))
  have hf := credit (t := t) hm hu hg ⟨(short_height hd ht).1,by linarith [ht.2,hd.2]⟩
  rw [he] at hp
  unfold profit at hp
  linarith only [hp,hf]

#print axioms lower

end
end VortexM2.Sharp
