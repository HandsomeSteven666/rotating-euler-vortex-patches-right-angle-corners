import VortexM2.VerticalTip

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

def rate (m : ℕ) := 2/(m:ℝ)
def q (m : ℕ) (t : ℝ) := rate m / (Real.exp (rate m*t)-1)
def K (m : ℕ) (t z : ℝ) := q m t / rate m * (weight m (-z) - weight m z)

theorem qp (hm : 1 ≤ m) (ht : 0 < t) : 0 < q m t :=
  div_pos (rate_pos hm) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (rate_pos hm) ht)))

theorem qt (hm : 1 ≤ m) (ht : 0 < t) : q m t*t < 1 := by
  have h := mul_pos (show 0 < rate m from rate_pos hm) ht
  unfold q
  rw [div_mul_eq_mul_div,div_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))]
  linarith only [Real.add_one_lt_exp h.ne']

theorem wpos (m : ℕ) (x : ℝ) : 0 < weight m x := Real.exp_pos _

theorem wanti (hm : 1 ≤ m) : Antitone (weight m) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (rate_pos hm).le))

theorem wshift (hm : 1 ≤ m) (ht : 0 < t) (x : ℝ) :
    q m t * weight m (x-t) = (rate m+q m t)*weight m x := by
  have hp := Real.one_lt_exp_iff.mpr (mul_pos (show 0 < rate m from rate_pos hm) ht)
  have he : q m t * (Real.exp (rate m*t)-1) = rate m :=
    div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
  have hw : weight m (x-t) = Real.exp (rate m*t)*weight m x := by
    change Real.exp (-(rate m)*(x-t)) = _ * Real.exp (-(rate m)*x)
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hw]
  linear_combination weight m x * he

theorem qint (hm : 1 ≤ m) (ht : 0 < t) (x : ℝ) :
    q m t * (height m x - height m (x-t)) = weight m x := by
  have hb : 0 < rate m := rate_pos hm
  change q m t * ((1-weight m x)/rate m - (1-weight m (x-t))/rate m) = _
  field_simp
  linarith only [wshift hm ht x]

theorem qheight (hm : 1 ≤ m) (ht : 0 < t) : q m t * height m t = weight m t := by
  simpa [show height m 0 = 0 by simp [height,weight]] using qint hm ht t

theorem Kc (m : ℕ) (t : ℝ) : Continuous (K m t) :=
  continuous_const.mul (((weight_cont m).comp continuous_neg).sub (weight_cont m))

theorem Kd (m : ℕ) (hm : 1 ≤ m) (t x : ℝ) :
    HasDerivAt (K m t) (q m t*(weight m (-x)+weight m x)) x := by
  have hb := rate_pos hm
  convert ((((dw m (-x)).comp x (hasDerivAt_id' x).neg).sub (dw m x)).const_mul
    (q m t / rate m)) using 1
  unfold rate
  generalize 2/(m:ℝ) = b at *
  field_simp
  ring

theorem Kform (hm : 1 ≤ m) (ht : 0 < t) (x : ℝ) :
    K m t (t-x) = weight m x + q m t / rate m * (weight m x-weight m (t-x)) := by
  have hb : 0 < rate m := rate_pos hm
  unfold K
  rw [neg_sub]
  field_simp
  linarith only [wshift hm ht x]

theorem Khalf (hm : 1 ≤ m) (ht : 0 < t) : K m t (t/2) = weight m (t/2) := by
  simpa [show t-t/2 = t/2 by ring] using Kform hm ht (t/2)

theorem Kbounds (hm : 1 ≤ m) (ht : 0 < t) (hy : y ∈ Icc (t/2) t) :
    K m t (t-y) ∈ Icc 0 (weight m y) := by
  have hq := (div_pos (qp hm ht) (show 0 < rate m from rate_pos hm)).le
  constructor
  · exact mul_nonneg hq (sub_nonneg.mpr (wanti hm (by linarith [hy.2] : -(t-y) ≤ t-y)))
  rw [Kform hm ht]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq
    (sub_nonpos.mpr (wanti hm (by linarith [hy.1]))))

end
end VortexM2.Vertical
