import VortexM2.PrismBase
import VortexM2.SpanWeight

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector
open Margin (w)
open Exchange (cut corner)
variable {M A : ℝ}

theorem Order.weight (h : Order m F) (hs : s ∈ Ioc 0 Real.pi) :
    |w m F s| ≤ 1 := by
  rw [abs_of_pos (show 0 < w m F s from Real.exp_pos _)]
  exact weight_le _ (h.hf.range s hs).1

theorem Order.height (h : Order m F) (ht : t ∈ Ioc 0 Real.pi) :
    |Sector.height m (F t)| ≤ 2*t := by
  have hf := (h.hf.range t ht).1
  have hm : 2 ≤ m := by rcases h.small with rfl|rfl <;> decide
  have hv : 0 ≤ Sector.height m (F t) :=
    div_nonneg (sub_nonneg.mpr (weight_le _ hf)) (by positivity)
  rw [abs_of_nonneg hv]
  exact (sub_nonneg.mp (height_gap hm hf).1).trans (h.bound _ ht)

theorem Order.flux (h : Order m F) (hs : s ∈ Ioc 0 Real.pi) (hl : s ≤ 1/1024) :
    |s*kernelU s (F s)| ≤ 101/100 := by
  have hp := (h.hf.range s hs).1
  have hn := top_n hs (F s)
  have hu : 0 ≤ kernelU s (F s) :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hp) hn.le)
  rw [abs_of_nonneg (mul_nonneg hs.1.le hu)]
  refine (Span.unweighted hs hp hn).trans ?_
  unfold Ceiling.massPrice
  linarith only [hl,pow_le_pow_left₀ hs.1.le hl 2]

theorem Order.deposit (h : Order m F) (P : ℝ → ℝ)
    (hs : s ∈ Ioc 0 Real.pi) (hl : s ≤ 1/1024) (ht : t ∈ Ioc 0 Real.pi) :
    |2*(P t*Sector.height m (F t))*w m F s*(s*kernelU s (F s))| ≤ 101/25 * Fold.major P t := by
  rw [Fold.major,abs_mul (P t) t,abs_of_pos ht.1]
  rw [abs_mul,abs_mul,abs_mul,abs_mul (P t),abs_of_pos (two_pos : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.height ht) (abs_nonneg (P t)))
      two_pos.le) (h.weight hs) (abs_nonneg _) (by have := ht.1;positivity))
    (h.flux hs hl) (abs_nonneg _) (by have := ht.1;positivity)).trans_eq ?_
  ring

theorem Order.difference (h : Order m F) (hs : s ∈ Ioc 0 Real.pi)
    (ht : t ∈ Ioc 0 Real.pi) (hd : s ≤ δ)
    (ha : |P s| ≤ M) (hb : |P t| ≤ M) :
    |Exchange.changeWeight m F P s t| ≤ 2*δ*M := by
  have hu := (abs_nonneg _).trans ha
  rw [Exchange.changeWeight,abs_mul,abs_of_pos hs.1]
  refine (mul_le_mul hd (abs_sub _ _) (abs_nonneg _) (hs.1.le.trans hd)).trans ?_
  rw [abs_mul,abs_mul]
  have he := mul_le_mul ha (h.weight ht) (abs_nonneg _) hu
  have hv := mul_le_mul hb (h.weight hs) (abs_nonneg _) hu
  exact (mul_le_mul_of_nonneg_left (add_le_add he hv) (hs.1.le.trans hd)).trans_eq (by ring)

end
end VortexM2.Prism
