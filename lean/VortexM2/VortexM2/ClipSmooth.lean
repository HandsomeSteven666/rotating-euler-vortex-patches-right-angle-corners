import VortexM2.ClipBounded

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

variable {p : ℝ}

theorem diff_le (m : ℕ) (C : ℝ → ℝ) (h : Ridge.Data F) (hp : 0 < p)
    (hs : s ∈ Ioc 0 Real.pi) (d r x : ℝ) :
    diff (raw m F d r) C x s ≤ diff (reduced m F d r p) C x s + p*extra m F p s := by
  have he : raw m F d r s-x*C s = reduced m F d r p s - x*C s - s*extra m F p s := by
    rw [reduced_eq]
    ring
  rw [diff,he,diff]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (mul_nonneg hs.1.le (extra_range m h hp hs).1)]
  rcases le_total s p with ht|ht
  · exact mul_le_mul_of_nonneg_right ht (extra_range m h hp hs).1
  rw [extra_out m F hp hs ht,mul_zero,mul_zero]

theorem score_le (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : p ∈ Ioc 0 Real.pi) (hi : SourceInt m F d)
    (hc : Integrable C phaseMeasure) (x : ℝ) :
    score (raw m F d r) C x ≤ score (reduced m F d r p) C x + 4*p^2 := by
  have ha := diff_int (reduced_int h hd hr hp.1 hi) hc x
  have hb := (extra_int m h hp.1).const_mul p
  refine le_trans ?_ (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (fee0_bounds m h hp).2 hp.1.le).trans_eq (show p*(4*p) = 4*p^2 by ring)))
  rw [score,score,fee0,← integral_const_mul,← integral_add ha hb]
  exact integral_mono_ae (diff_int (raw_int h hd hr hi) hc x) (ha.add hb)
    ((Sector.regular_ae d).mono fun _ hs => diff_le m C h hp.1 hs.1 d r x)

structure Bounds (m : ℕ) (F C : ℝ → ℝ) (d z r p a b : ℝ) : Prop where
  radius : r ∈ Ioc 0 d
  start : p ∈ Ioc 0 Real.pi
  interval : area m F d r p ∈ Icc a b
  left : score (reduced m F d r p) C (d*(a-4*p)) ≤ room d r z (a-4*p) - 4*p^2
  right : score (reduced m F d r p) C (d*(b+4*r)) ≤ room d r z (a-4*p) - 4*p^2

theorem endpoints (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hi : SourceInt m F d) (hc : Integrable C phaseMeasure) (he : Bounds m F C d z r p a b) :
    Endpoints m F C d z r (a-4*p) b := by
  refine ⟨he.radius,?_,?_,?_⟩
  · have ha := area_eq m h hd he.radius he.start.1
    have hh := fee0_bounds m h he.start
    constructor <;> linarith only [ha,hh.1,hh.2,he.interval.1,he.interval.2]
  · exact (score_le h hd he.radius he.start hi hc _).trans (le_sub_iff_add_le.mp he.left)
  exact (score_le h hd he.radius he.start hi hc _).trans (le_sub_iff_add_le.mp he.right)

def Rows (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (z : ℝ) :=
  ∀ d ∈ Ioc 0 Real.pi, ∃ r p a b, Bounds m F (C d) d z r p a b

theorem test_of_rows {W : ℝ → ℝ → ℝ} (h : Ridge.Data F)
    (hi : ∀ d ∈ Ioc 0 Real.pi, SourceInt m F d)
    (hc : ∀ d, Integrable (W d) phaseMeasure) (he : Rows m F W z) :
    Test m F W z := by
  intro d hd
  obtain ⟨r,p,a,b,hb⟩ := he d hd
  exact ⟨r,a-4*p,b,endpoints h hd (hi d hd) (hc d) hb⟩

end
end VortexM2.Clip
