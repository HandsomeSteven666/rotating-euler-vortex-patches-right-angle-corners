import VortexM2.SapCoefficient
import VortexM2.SapHigh

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {g : ℝ} {f q : ℕ → ℝ} {Q : Bank}

theorem weighted_error (hu : ‖u‖*8^i ≤ a) (hp : 0 ≤ e)
    (he : |x-y| ≤ 8^i*e) :
    |2*u.re*x - 2*u.re*y| ≤ 2*a*e := by
  have hh := mul_real_error (le_refl ‖u‖) he
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hu hp])

theorem Bounds.change (hc : Bounds g t u) (hp : 0 ≤ e)
    (he : ∀ j, |f (j+1)-q (j+1)| ≤ 8^j*e) (h0 : f 0 = q 0) (n : ℕ) :
    |combine g u f n - combine g u q n| ≤ 2*((n:ℝ)+1)*t*e := by
  have hr := mul_nonneg hc.pos hp
  induction n with
  | zero =>
    have hf := he 0
    rw [pow_zero,one_mul] at hf
    rw [combine,combine,Nat.cast_zero]
    exact (mul_real_error hc.first hf).trans (by linarith only [hr])
  | succ n ih =>
    have ht : |f n-q n| ≤ 8^n*e := by
      cases n with
      | zero => rw [h0,sub_self,abs_zero];positivity
      | succ n =>
        rw [pow_succ]
        exact (he n).trans (by linarith only [mul_nonneg (show (0:ℝ) ≤ 8^n by positivity) hp])
    have h1 := weighted_error (hc.left n) hp ht
    have h2 := weighted_error (hc.center n) hp (he n)
    have h3 := weighted_error (hc.right n) hp (he (n+1))
    rw [combine,combine,add_sub_add_comm,add_sub_add_comm (combine g u f n + _),
      add_sub_add_comm (combine g u f n),Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ih h1)) h2))
      h3).trans ?_)
    linarith only [hr]

def longValue (Q : Bank) (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if 96*d < Real.pi then
    (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d))
      (approx Q m (96*d)) 24
  else 0

theorem long_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F Q) (hd : d ∈ Ioc 0 Real.pi)
    (hl : floorAngle ≤ 96*d) :
    |long m 24 F d - longValue Q m F d| ≤ farCost := by
  rw [longValue]
  split
  next hh =>
    have hv := hd.1
    have he := site hm.1 hv hh.le ⟨(hg.cap d hd).1,Atlas.graph_bound ht hg hd⟩
    have hx := estimate hm hg.meas hc ⟨hl,hh.le⟩
    have hz : moment m F (96*d) 0 = approx Q m (96*d) 0 := by
      rw [approx,moment_zero hm.1 ⟨by positivity,hh.le⟩]
    have hb := he.change (by positivity) hx hz 24
    have hp : 0 < m := lt_of_lt_of_le (by decide) hm.1
    rw [long,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    calc
      (m:ℝ)/d^2*(2*((24:ℕ)+1:ℝ)*(d/m)*(96*d*128/2^80)) = 614400/2^80 := by
        push_cast
        field_simp
        ring
      _ ≤ _ := by norm_num [farCost]
  next hh =>
    rw [long_end _ _ _ (le_of_not_gt hh),sub_self,abs_zero]
    unfold farCost
    positivity

end
end VortexM2.Sap
