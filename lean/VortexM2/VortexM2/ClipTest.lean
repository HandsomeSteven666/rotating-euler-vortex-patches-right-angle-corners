import VortexM2.ClipTransfer

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def room (d r z a : ℝ) := z*d*a - ((1-z)*d+r)*(4*r)

structure Endpoints (m : ℕ) (F C : ℝ → ℝ) (d z r a b : ℝ) : Prop where
  radius : r ∈ Ioc 0 d
  interval : mass m F d r ∈ Icc a b
  left : score (raw m F d r) C (d*a) ≤ room d r z a
  right : score (raw m F d r) C (d*(b+4*r)) ≤ room d r z a

theorem paid (hd : 0 < d) (hr : 0 < r) (hz : z ∈ Icc 0 1)
    (ha : a ≤ x) (hu : u ≤ 4*r) :
    room d r z a + (d+r)*u ≤ |d*(x+u)| * z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1)
  have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) hd.le) hr.le
  rw [room]
  linarith only [mul_le_mul_of_nonneg_left hu hh,mul_le_mul_of_nonneg_left ha (mul_nonneg hz.1 hd.le)]

theorem check (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hz : z ∈ Icc 0 1)
    (hi : SourceInt m F d) (hc : Integrable C phaseMeasure)
    (he : Endpoints m F C d z r a b) :
    (∫ s, |exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * z := by
  have hr := he.radius
  have hx := cost_bounds m h hd hr
  have hq := total_eq m h hd hr
  have ht : d * Scalar.total m F d ∈ Icc (d*a) (d*(b+4*r)) := by
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_left (he.interval.1.trans (le_add_of_nonneg_right hx.1)) hd.1.le,
      mul_le_mul_of_nonneg_left (add_le_add he.interval.2 hx.2) hd.1.le⟩
  have hu := segment (raw_int h hd hr hi) hc ht he.left he.right
  refine (transfer h hd hr hi hc).trans ((add_le_add hu le_rfl).trans ?_)
  rw [hq]
  exact paid hd.1 hr.1 hz he.interval.1 hx.2

def Test (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (z : ℝ) :=
  ∀ d ∈ Ioc 0 Real.pi, ∃ r a b, Endpoints m F (C d) d z r a b

end
end VortexM2.Clip
