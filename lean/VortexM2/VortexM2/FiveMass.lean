import VortexM2.FiveSlab

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def mass (l u : ℝ) (f : ℝ → ℝ) := ∫ y in l..u, weight 5 y * f y
def correction (l u t x z : ℝ) := mass l u (fun y => corr x z (t-y))
def moment (l u t : ℝ) (n : ℕ) := mass l u (fun y => decay (t-y)^n)
def base (L p q z : ℝ) := z*L - delta*(z*p+(z-Real.sin z)*q)

theorem mass_int {f : ℝ → ℝ} (hf : Continuous f) (l u : ℝ) :
    IntervalIntegrable (fun y => weight 5 y * f y) volume l u :=
  ((weight_cont _).mul hf).intervalIntegrable _ _

theorem lift_cont : Continuous liftCost := by unfold liftCost; fun_prop

theorem tilt_cont : Continuous tilt := Real.continuous_sinh.div
  ((Real.continuous_cosh.sub continuous_const).pow 2) (fun _ => pow_ne_zero _ (Barrier.Npi _).ne')

theorem slab_cont (x z : ℝ) : Continuous (slabCost x z) := by
  unfold slabCost
  exact (((continuous_const.mul lift_cont).sub (continuous_const.mul
    ((continuous_const.mul Barrier.ui).add (continuous_const.mul tilt_cont)))).add
      ((corr_cont _ _).comp (continuous_const.sub continuous_id'))).sub
        ((corr_cont _ _).comp (continuous_const.sub continuous_id'))

theorem slab_total (l u x z : ℝ) : mass l u (slabCost x z) =
    base (mass l u liftCost) (mass l u (kernelU Real.pi)) (mass l u tilt) z +
      correction l u roof 0 z - correction l u level x z := by
  have i := (mass_int lift_cont l u).const_mul z
  have j := (mass_int Barrier.ui l u).const_mul z
  have k := (mass_int tilt_cont l u).const_mul (z-Real.sin z)
  have h (t x : ℝ) : IntervalIntegrable (fun y => weight 5 y * corr x z (t-y)) volume l u :=
    mass_int ((corr_cont x z).comp ((continuous_const (y := t)).sub continuous_id')) l u
  have he (y : ℝ) : weight 5 y * slabCost x z y =
      z*(weight 5 y*liftCost y) - delta*(z*(weight 5 y*kernelU Real.pi y)+
        (z-Real.sin z)*(weight 5 y*tilt y)) + weight 5 y*corr 0 z (roof-y) -
          weight 5 y*corr x z (level-y) := by unfold slabCost;ring
  unfold base correction mass
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((i.sub ((j.add k).const_mul delta)).add (h roof 0)) (h level x),
    intervalIntegral.integral_add (i.sub ((j.add k).const_mul delta)) (h roof 0),
    intervalIntegral.integral_sub i ((j.add k).const_mul delta),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add j k,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem correction_sum (hl : 0 ≤ l) (hu : l ≤ u) (t x z : ℝ) :
    HasSum (fun n => freq n x z * moment l u t n) (correction l u t x z) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n y => freq n x z * (weight 5 y * decay (t-y)^n))
    (a := l) (b := u) (μ := volume) (fun n _ => 2/(n:ℝ)^2)
    (fun n => (show Continuous (fun y => freq n x z * (weight 5 y * decay (t-y)^n)) by
      unfold decay weight;fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun y hy => by
      rw [uIoc_of_le hu] at hy
      dsimp only
      rw [mul_left_comm,norm_mul,Real.norm_eq_abs,abs_of_pos (Vertical.wpos _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le 5 (hl.trans hy.1.le))).trans
        (freq_bound _ _ _ _)))
    (ae_of_all _ (fun _ _ => bound_sum)) (continuous_const.intervalIntegrable _ _)
    (f := fun y => weight 5 y * corr x z (t-y)) (ae_of_all _ (fun y _ => by
      simpa only [mul_left_comm (weight 5 y)] using (corr_sum x z (t-y)).mul_left (weight 5 y)))
  simp_rw [intervalIntegral.integral_const_mul] at h
  exact h

end
end VortexM2.Five
