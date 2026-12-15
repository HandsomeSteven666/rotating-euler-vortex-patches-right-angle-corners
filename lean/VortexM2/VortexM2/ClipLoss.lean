import VortexM2.ClipLog
import VortexM2.ClipPair
import VortexM2.MfoldEnvelope

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def excess (d r t s y : ℝ) :=
  drop r (kernelDminus d t s y) + drop r (kernelDplus d t s y)

theorem direct (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s) (t y : ℝ) :
    limit (s-d) ≤ kernelDminus d t s y ∧ kernelDminus d t s y ≤ kernelDplus d t s y := by
  constructor
  · exact kernelN_angular_minorant (s:=s-d) (y:=t-y)
      (abs_le.mpr ⟨by linarith [hs.1.1,hd.2],by linarith [hs.1.2,hd.1]⟩)
  rw [kernelDminus,kernelDplus,Real.cos_sub,Real.cos_add]
  linarith only [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.1.le hs.1.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi hd.1 hd.2)]

theorem reflected (hd : d ∈ Icc 0 Real.pi) (hr : r ∈ Ioc 0 d)
    (hs : Sector.Regular d s) (t y : ℝ) :
    drop r (kernelDplus d t s y) ≤ toll d r (2*Real.pi-s) := by
  have he : 2*Real.pi-s ≠ d := fun h => hs.2.2 (by linarith only [h])
  rcases le_total (s+d) Real.pi with h|h
  · have ha : r ≤ s+d := by linarith only [hr.2,hs.1.1]
    have hb : limit r ≤ limit (s+d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le ha 2) (by positivity)
    have hh : limit (s+d) ≤ kernelDplus d t s y := kernelN_angular_minorant (s:=s+d)
      (y:=t-y) (by rw [abs_of_pos (hr.1.trans_le ha)]; exact h)
    rw [drop_zero (hb.trans hh),toll_eq hr.1 he]
    exact mul_nonneg two_pos.le (le_max_left _ _)
  refine drop_le hr.1 he ?_
  have hp : |2*Real.pi-s-d| ≤ Real.pi := abs_le.mpr
    ⟨by linarith only [hs.1.2,hd.2,Real.pi_pos],by linarith only [h]⟩
  have hx := kernelN_angular_minorant (y:=t-y) hp
  rw [kernelN,show 2*Real.pi-s-d = 2*Real.pi-(s+d) by ring,Real.cos_two_pi_sub] at hx
  rw [show 2*Real.pi-s-d = 2*Real.pi-(s+d) by ring]
  exact hx

theorem excess_bounds (hd : d ∈ Icc 0 Real.pi) (hr : r ∈ Ioc 0 d)
    (hs : Sector.Regular d s) (t y : ℝ) :
    excess d r t s y ∈ Icc 0 (fee d r s) := by
  have h := direct hd hs t y
  have hp : 0 < limit (s-d) := mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.2.1))
  have hm := hp.trans_le h.1
  exact ⟨add_nonneg (drop_pos r hm) (drop_pos r (hm.trans_le h.2)),
    add_le_add (drop_le hr.1 hs.2.1 h.1) (reflected hd hr hs t y)⟩

theorem outside (hd : d ∈ Icc 0 Real.pi) (hr : r ∈ Ioc 0 d)
    (hs : Sector.Regular d s) (h : d+r ≤ s) (t y : ℝ) :
    excess d r t s y = 0 := by
  have ha := direct hd hs t y
  have hb := (limit_mono hr.1.le ((show r ≤ s-d by linarith only [h]).trans (le_abs_self _))).trans ha.1
  rw [excess,drop_zero hb,drop_zero (hb.trans ha.2),add_zero]

end
end VortexM2.Clip
