import VortexM2.CornerCone

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem core (hd : d ∈ Zone) (hs : Regular d s) (hsd : s ≤ d) :
    Tip.core d s ≤ weight 2 (old s) * Tip.delta d (old d) s (old s) := by
  let y := old s
  let t := old d
  have h₀ := hs.1.1
  have h₁ := hd.1
  have hn : s ∈ Ioc 0 (1/100) := ⟨h₀,by linarith [small hd]⟩
  have hu := (error hd hs.1).2 hn.2
  obtain ⟨hp,hp',hp''⟩ := Arc.pos (t := t) (y := y) (inner hd) hs
  have ha := (local_box hs.1 hn.2).1
  let R := kernelN s y * Real.exp 1 * (d/s)^2
  have hr : 0 < R := by unfold R; positivity
  have hs' : 1 ≤ (d/s)^2 := one_le_pow₀ ((one_le_div h₀).mpr hsd)
  have he : kernelN s y + 13/10*d^2 ≤ R := by
    have h := mul_le_mul_of_nonneg_right ha (sq_nonneg (d/s))
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ h₀.ne'] at h
    unfold R
    linarith only [h, mul_le_mul_of_nonneg_left hs' hp.le,
      mul_le_mul_of_nonneg_right Tip.exp1 (mul_nonneg hp.le (sq_nonneg (d/s))),sq_nonneg d]
  have ht' : 0 ≤ t := (size (Arc.phase (inner hd))).1
  have hpq : kernelDminus d t s y + kernelDplus d t s y ≤ 2*R := by
    linarith only [Tip.avg (s := s) (d := d) (size hs.1).1 ht',mul_nonneg (size hs.1).1 ht',he,hu]
  have hl : Real.log (kernelDminus d t s y)+Real.log (kernelDplus d t s y) ≤
      2*Real.log R := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [Tip.tangent hp' hr,Tip.tangent hp'' hr,hpq]
  have hr' : Real.log R = Real.log (kernelN s y)+1+2*(Real.log d-Real.log s) := by
    unfold R
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity),
      Real.log_exp,Real.log_pow,Real.log_div h₁.ne' h₀.ne']
    norm_num
  have hδ : -2+4*(Real.log s-Real.log d) ≤ Tip.delta d t s y := by
    unfold Tip.delta kernelW
    linarith only [hl,hr']
  have h0 : -2+4*(Real.log s-Real.log d) ≤ 0 := by
    linarith [Real.log_le_log h₀ hsd]
  have hw : 0 ≤ weight 2 y := (Real.exp_pos _).le
  exact (le_mul_of_le_one_left h0 (weight_le 2 (size hs.1).1)).trans
    (mul_le_mul_of_nonneg_left hδ hw)

theorem annulus (hd : d ∈ Zone) (hs : Regular d s) (hu : s ≤ 1/100) :
    Tip.ring1 d s ≤ weight 2 (old s) * Tip.delta d (old d) s (old s) := by
  have hp := hs.1.1
  have h0 := hd.1
  have hn := (Arc.pos (y := old s) (t := old d) (inner hd) hs).1
  obtain ⟨hy,hh,_⟩ := size hs.1
  obtain ⟨ha,hb,_⟩ := local_box hs.1 hu
  have hl := short ⟨hp,hu⟩
  have hr : 3/2*kernelN s (old s) ≤ 198/100*old s*s := by
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_right hl hp.le,sq_nonneg s]
  have h1 : kernelN s (old s)*(3/2*d/s) ≤ 2*old s*old d := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hr h0.le,
      mul_le_mul_of_nonneg_left (target hd).1 (mul_nonneg hy hp.le)]
  have h2 : 2*Tip.err d (old d) (old s) ≤ kernelN s (old s)*(7/2*d^2/s^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_right ((error hd hs.1).2 hu) (sq_nonneg s),
      mul_le_mul_of_nonneg_right ha (sq_nonneg d),sq_nonneg (s*d)]
  have h : 3/2*d/s - 7/2*d^2/s^2 ≤ Tip.delta d (old d) s (old s) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h1,h2,step hd hs]
  have hw : 98/100 ≤ weight 2 (old s) := by
    rw [weight_two]
    linarith only [Real.add_one_le_exp (-old s),hh,hu]
  unfold Tip.ring1
  rw [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_assoc,mul_div_assoc]
  rw [mul_div_assoc,mul_div_assoc] at h
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ weight 2 (old s) from (Real.exp_pos _).le),
    mul_le_mul_of_nonneg_right (weight_le 2 hy) (show 0 ≤ d^2/s^2 by positivity),
    mul_le_mul_of_nonneg_right hw (div_pos h0 hp).le,(div_pos h0 hp).le]

theorem remote (hd : d ∈ Zone) (hs : Regular d s) (hl : 1/100 < s) :
    0 ≤ weight 2 (old s)*Tip.delta d (old d) s (old s) := by
  have hp := hd.1
  have hy : 1/200 ≤ old s := by
    linarith only [(Wall.qrange ⟨hs.1.1.le,hs.1.2⟩).1,low hs.1,hl]
  have hn := (Arc.pos (y := old s) (t := old d) (inner hd) hs).1
  apply mul_nonneg (Real.exp_pos _).le
  apply nonneg_of_mul_nonneg_right _ hn
  linarith only [mul_le_mul hy (target hd).1 (by positivity) (size hs.1).1,
    mul_le_mul_of_nonneg_right (small hd) hp.le,(error hd hs.1).1,step hd hs,hp]

end
end VortexM2.Corner
