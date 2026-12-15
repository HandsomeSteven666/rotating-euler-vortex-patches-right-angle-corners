import VortexM2.CeilingCancel

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def pivot (d : ℝ) := Real.arccos ((Real.cos d-1)/2)

theorem pivot_ok (d : ℝ) :
    pivot d ∈ Icc 0 Real.pi ∧ Real.cos (pivot d) = (Real.cos d-1)/2 := by
  refine ⟨⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  exact Real.cos_arccos (by linarith [Real.neg_one_le_cos d]) (by linarith [Real.cos_le_one d])

theorem subtract (s d : ℝ) :
    pair s Real.pi 0 - pair s d 0 =
      (1+Real.cos d)*(2*Real.cos s+1-Real.cos d) := by
  rw [zero_pair,zero_pair,gap,gap,gap,Real.cos_pi]
  ring

theorem cross (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (he : Regular Real.pi s)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 Real.pi)) :
    f (pivot d)*(turn 0 d s-turn 0 Real.pi s) ≤ f s*(turn 0 d s-turn 0 Real.pi s) := by
  obtain ⟨hr,hr'⟩ := pivot_ok d
  have ha : s ∈ Icc 0 Real.pi := ⟨hs.1.1.le,hs.1.2⟩
  obtain ⟨h1,e1⟩ := turn_log hd hs 0
  obtain ⟨h2,e2⟩ := turn_log (show Real.pi ∈ Ioc 0 Real.pi from ⟨Real.pi_pos,le_rfl⟩) he 0
  have hp : 0 ≤ 1+Real.cos d := by linarith [Real.neg_one_le_cos d]
  rw [e1,e2]
  rcases le_total s (pivot d) with h|h
  · have hx := Real.cos_le_cos_of_nonneg_of_le_pi ha.1 hr.2 h
    have hh : pair s d 0 ≤ pair s Real.pi 0 := sub_nonneg.mp (by
      rw [subtract]
      exact mul_nonneg hp (by linarith))
    exact mul_le_mul_of_nonneg_right (hf ha hr h) (by linarith only [Real.log_le_log h1 hh])
  have hx := Real.cos_le_cos_of_nonneg_of_le_pi hr.1 ha.2 h
  have hh : pair s Real.pi 0 ≤ pair s d 0 := sub_nonpos.mp (by
    rw [subtract]
    exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith))
  exact mul_le_mul_of_nonpos_right (hf hr ha h) (by linarith only [Real.log_le_log h2 hh])

theorem worst {f : ℝ → ℝ} (hd : d ∈ Ioc 0 Real.pi) (hf : AntitoneOn f (Icc 0 Real.pi))
    (hi : Integrable (fun s => f s*turn 0 Real.pi s) phaseMeasure)
    (hj : Integrable (fun s => f s*turn 0 d s) phaseMeasure) :
    (∫ s, f s*turn 0 Real.pi s ∂phaseMeasure) ≤ ∫ s, f s*turn 0 d s ∂phaseMeasure := by
  obtain ⟨i,ei⟩ := zero_turn (show Real.pi ∈ Ioc 0 Real.pi from ⟨Real.pi_pos,le_rfl⟩)
  obtain ⟨j,ej⟩ := zero_turn hd
  have h := integral_mono_ae ((j.sub i).const_mul (f (pivot d))) (hj.sub hi) (by
    filter_upwards [regular_ae d,regular_ae Real.pi] with s hs he
    simp only [Pi.sub_apply,← mul_sub]
    exact cross hd hs he hf)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub j i,ei,ej,sub_zero,mul_zero,integral_sub hj hi] at h
  exact sub_nonneg.mp h

#print axioms worst

end
end VortexM2.Pole
