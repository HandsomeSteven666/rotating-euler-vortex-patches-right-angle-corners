import VortexM2.ExchangeRate
import VortexM2.ExchangeIntegral

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def penalty (u v r p : ℝ) := 4*u*r^2+4*v*p

theorem Rate.pointwise (h : Rate P u v) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (hp : 0 < p) (ht : Regular s t) :
    |Margin.integralTerm m F P s t - kernel m F P r p s t| ≤
      (u*r)*cover s r t + v*Clip.extra m F p t := by
  have he := (support hs hr ht (F s) (F t)).1
  have hv := (Clip.extra_range m hf hp ht.1).1
  rw [decompose]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg he.1]
    have hu := mul_nonneg (h.bounds.1.trans h.bounds.2) hr.le
    by_cases hc : Clip.excess s r (F s) t (F t) = 0
    · rw [hc,mul_zero];exact mul_nonneg hu (he.1.trans he.2)
    exact mul_le_mul (h.supported hm hf hs hr ht hc) he.2 he.1 hu
  rw [abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_right (h.size _ hs) hv

theorem Rate.estimate (h : Rate P u v) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hs : s ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 Real.pi) (hp : p ∈ Ioc 0 Real.pi)
    (ht : Table (fun t l k => kernel m F P r p s t ∈ Icc l k) 0 Real.pi a b) :
    Margin.mixed m F P s ∈ Icc (a-penalty u v r p) (b+penalty u v r p) := by
  obtain ⟨hi,he⟩ := ht.integral (kernel_meas m hf.meas h.measurable s r p).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ hx => hx)
  have hg := integral_gap (term_meas m hf.meas h.measurable s) hi
    (((cover_int s r).const_mul (u*r)).add'' ((Clip.extra_int m hf hp.1).const_mul v))
    ((regular_ae s).mono fun _ hh => h.pointwise hm hf hs hr.1 hp.1 hh)
  rw [integral_add ((cover_int s r).const_mul (u*r)) ((Clip.extra_int m hf hp.1).const_mul v),
    integral_const_mul,integral_const_mul,cover_mass hs hr] at hg
  have ha := mul_le_mul_of_nonneg_left (Clip.fee0_bounds m hf hp).2 h.bounds.1
  rw [Clip.fee0] at ha
  unfold Margin.mixed penalty
  constructor <;> linarith only [he.1,he.2,hg.1,hg.2,ha]

end
end VortexM2.Exchange
