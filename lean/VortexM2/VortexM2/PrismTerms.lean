import VortexM2.PrismBase

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector
open Margin (w)
open Exchange (cut corner)
variable {M A : ℝ}

def head (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :=
  2*(s*P s)*w m F t*(F s + Real.log (max (kernelN t (F t)) (Clip.limit (corner m))))

def side (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :=
  2*P t*w m F s*(s*F t+s*Real.log (kernelN s (F s)))

theorem bounded (hy : y ∈ Icc (0:ℝ) (16/5)) : |y| ≤ 4 := by
  rw [abs_of_nonneg hy.1]
  exact hy.2.trans (by norm_num)

theorem Order.head_le (h : Order m F) (hs : s ∈ Ioc 0 Real.pi)
    (ht : t ∈ Ioc 0 Real.pi) (hd : s ≤ δ) (ha : |P s| ≤ M) (hw : |w m F t| ≤ 1) :
    |head m F P s t| ≤ 72*δ*M := by
  have hm := (abs_nonneg _).trans ha
  have hg := hs.1.trans_le hd
  rw [head,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos hs.1]
  have he := (abs_add_le _ _).trans (add_le_add (bounded (h.hf.range s hs))
    (front_log m t (h.hf.range t ht)))
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul hd ha (abs_nonneg _) hg.le) two_pos.le) hw (abs_nonneg _) (by positivity))
    he (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Order.side_le (h : Order m F) (hs : s ∈ Ioc 0 Real.pi)
    (ht : t ∈ Ioc 0 Real.pi) (hδ : 1/32768 ≤ δ) (hd : s ≤ δ)
    (hb : |P t| ≤ M) (hw : |w m F s| ≤ 1) :
    |side m F P s t| ≤ 56*δ*M := by
  have hm := (abs_nonneg _).trans hb
  have hg := hs.1.trans_le hd
  have hf : |s*F t| ≤ δ*4 := by
    rw [abs_mul,abs_of_pos hs.1]
    exact mul_le_mul hd (bounded (h.hf.range t ht)) (abs_nonneg _) hg.le
  have he := (abs_add_le _ _).trans (add_le_add hf (weighted_log hs (h.hf.range s hs) hδ hd))
  rw [side,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb two_pos.le)
    hw (abs_nonneg _) (by positivity)) he (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end VortexM2.Prism
