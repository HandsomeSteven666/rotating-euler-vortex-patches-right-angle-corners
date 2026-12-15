import VortexM2.FlatWeight

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def plain (d t s y : ℝ) := flatW d t s y - 2*t/s*mellinC (y/s)

theorem correction (h : Region d t s y) (hm : 2 ≤ m) :
    |s*(2*height m t*(weight m y * kernelU s y) - 2*t/s*mellinC (y/s))| ≤
      2430*d*s + 4*d^2 := by
  have hd := h.small.angle.1
  have hp := h.angle.1
  have hs := h.angle.2
  have hg : Tail.Point s y := ⟨hp,hs.trans (h.small.mem.2.trans (by norm_num [Tail.cut])),h.height⟩
  have he := angular hm hg ⟨hp,hs.trans h.small.rng.2⟩
  rw [Tail.edge,Tail.mass] at he
  have hh : |s*(weight m y * kernelU s y)-mellinC (y/s)| ≤ 607*s := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hp]
  have ht : 0 ≤ height m t :=
    div_nonneg (sub_nonneg.mpr (weight_le m h.target.1)) (by positivity)
  have ha := height_gap hm h.target.1
  have hb := mul_le_mul (show |height m t| ≤ 2*d by
    rw [abs_of_nonneg ht];linarith only [ha.1,h.target.2]) hh (abs_nonneg _) (by positivity)
  have hc : |t-height m t| ≤ 2*d^2 := by
    rw [abs_of_nonneg ha.1]
    linarith only [ha.2,pow_le_pow_left₀ h.target.1 h.target.2 2]
  have hf := mul_le_mul hc (c_bound (y/s)) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hb hf
  rw [mul_sub,← mul_assoc s (2*t/s),mul_div_cancel₀ _ hp.ne',abs_le]
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hf).1,(abs_le.mp hf).2,mul_pos hd hp]

def cost (d s : ℝ) := 16000*d*start d + 5*start d*extra d s

theorem extra_nn (d s : ℝ) (hd : 0 < d) : 0 ≤ extra d s := by
  unfold extra
  exact indicator_nonneg (fun x _ => mul_nonneg (by positivity) (nearWEnvelope_nonneg _)) s

theorem cost_nn (h : Tiny d) (s : ℝ) : 0 ≤ cost d s := by
  have hp := h.angle.1
  have hr := h.mem.1
  have he := extra_nn d s hp
  unfold cost
  positivity

theorem point (h : Region d t s y) (hm : 2 ≤ m) :
    5*s * |weight m y*K m d t s y - plain d t s y| ≤ cost d s := by
  have hd := h.small.angle.1
  have hs := h.angle.1
  have hw := mul_le_mul_of_nonneg_left (weighted_W h hm) hs.le
  rw [show s * |weight m y*kernelW d t s y - flatW d t s y| =
    |s * (weight m y*kernelW d t s y - flatW d t s y)| by rw [abs_mul,abs_of_pos hs]] at hw
  have hc := correction h hm
  rw [← abs_of_pos (by positivity : 0 < 5*s),← abs_mul,abs_le,K,plain,cost]
  constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2,mul_le_mul_of_nonneg_right h.angle.2 hd.le,
    mul_le_mul_of_nonneg_right h.small.below hd.le,
    mul_le_mul_of_nonneg_right h.angle.2 (extra_nn d s hd),
    mul_pos hd h.small.mem.1]

end
end VortexM2.Flat
