import VortexM2.FlowPoint

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

def correction (H J : ℝ) := H^2/(3*J)+H^4/(30*J)+H^4/(15*J^2)
def primitive (H J y : ℝ) := y^3/(3*J) + y^5/(30*J) +
    (H^2*(y^3/3) - y^5/5)/(2*J^2)

theorem pd (H J y : ℝ) : HasDerivAt (primitive H J) (pen H J y) y := by
  have h3 := hasDerivAt_pow 3 y
  have h5 := hasDerivAt_pow 5 y
  convert ((h3.div_const (3*J)).add (h5.div_const (30*J))).add
    ((((h3.div_const 3).const_mul (H^2)).sub (h5.div_const 5)).div_const (2*J^2)) using 1
  unfold pen
  norm_num
  ring

def column (m : ℕ) (D H : ℝ) :=
  height m H + Real.log (den D H/D) - (1-weight m H)*correction H (den D H)
def inner (m : ℕ) (D y : ℝ) := weight m y*(1+rate D y)

theorem cont (m : ℕ) (h : 0 < D) : Continuous (inner m D) :=
  (weight_cont _).mul (continuous_const.add (Real.continuous_sinh.div
    ((Real.continuous_cosh.sub continuous_const).add continuous_const) (fun y => (pos h y).ne')))

theorem column_bound (hm : 1 ≤ m) (h : 0 < D) (hx : 0 < H) :
    (∫ y in (0:ℝ)..H, inner m D y) ≤ column m D H := by
  let J := den D H
  let q := (1-weight m H)/H
  let f (y : ℝ) := height m y + Real.log (den D y) - q*primitive H J y
  let df (y : ℝ) := weight m y + rate D y - q*pen H J y
  have hd (y : ℝ) : HasDerivAt f (df y) y := by
    have hu : HasDerivAt (den D) (Real.sinh y) y :=
      ((Real.hasDerivAt_cosh y).sub_const 1).add_const _
    exact ((dh hm y).add (hu.log (pos h y).ne')).sub ((pd H J y).const_mul _)
  have hf : Continuous df := by
    have hr : Continuous (rate D) := Real.continuous_sinh.div
      ((Real.continuous_cosh.sub continuous_const).add continuous_const)
      (fun y => (pos h y).ne')
    have hv : Continuous (pen H J) := by unfold pen; fun_prop
    exact ((weight_cont m).add hr).sub (continuous_const.mul hv)
  have hi := hf.intervalIntegrable (μ := volume) 0 H
  have hn : 0 ≤ q := div_nonneg (sub_nonneg.mpr (weight_le m hx.le)) hx.le
  have he : (∫ y in (0:ℝ)..H, inner m D y) ≤ ∫ y in (0:ℝ)..H, df y := by
    apply intervalIntegral.integral_mono_on hx.le ((cont m h).intervalIntegrable _ _) hi
    intro y hy
    have hr : 0 ≤ rate D y := div_nonneg (Real.sinh_nonneg_iff.mpr hy.1) (pos h y).le
    have hb : weight m y ≤ 1-q*y := linear m hx hy
    have hp : pen H J y ≤ y*rate D y := penalty hy h
    unfold inner df
    linarith only [mul_le_mul_of_nonneg_right hb hr,mul_le_mul_of_nonneg_left hp hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) hi] at he
  apply he.trans_eq
  have hz : height m 0 = 0 := by simp [height,weight]
  have hp : primitive H J H = H*correction H J := by unfold primitive correction; ring
  unfold f column
  rw [hp,show primitive H J 0 = 0 by simp [primitive],hz,show den D 0 = D by simp [den],
    Real.log_div (pos h H).ne' h.ne',← mul_assoc,show q*H = 1-weight m H from div_mul_cancel₀ _ hx.ne']
  unfold J
  ring

def sourceCol (m : ℕ) (s h : ℝ) := ∫ y in (0:ℝ)..h, weight m y*kernelU s y

theorem at_source (hm : 1 ≤ m) (hD : 0 < D) (h : D ≤ 1-Real.cos s)
    (hy : y ∈ Icc 0 H) (hH : 0 < H) : sourceCol m s y ≤ column m D H := by
  have he (x : ℝ) : den D x ≤ kernelN s x := by unfold den kernelN; linarith
  have hc : Continuous (fun x => weight m x*kernelU s x) :=
    (weight_cont _).mul (continuous_const.add (Real.continuous_sinh.div
      (Real.continuous_cosh.sub continuous_const) (fun x => ((pos hD x).trans_le (he x)).ne')))
  have hi := (cont m hD).intervalIntegrable (μ := volume)
  have hn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ rate D u :=
    div_nonneg (Real.sinh_nonneg_iff.mpr hu) (pos hD _).le
  refine le_trans ?_ (column_bound hm hD hH)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi _ H)]
  refine le_trans ?_ (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hy.2
    (fun u hu => mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (hn u (hy.1.trans hu.1))))))
  apply intervalIntegral.integral_mono_on hy.1 (hc.intervalIntegrable _ _) (hi _ _)
  intro u hu
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr hu.1) (pos hD _) (he u)) 1)
      (Vertical.wpos m _).le
#print axioms at_source

end
end VortexM2.Flow
