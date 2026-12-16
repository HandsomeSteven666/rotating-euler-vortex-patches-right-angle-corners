import VortexM2.BoundaryLogModeChange

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def sampledLong (m n : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if 96*d < Real.pi then
    (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d)) (sampledMoment m F (96*d)) n
  else 0

theorem sampled_long_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) (hn : n ≤ 29) :
    |long m n F d - sampledLong m n F d| ≤ farCost := by
  have hi : 1/2^200 ≤ d := by linarith only [ha]
  rw [sampledLong]
  split
  · rename_i hh
    have hv : 1/2^200 ≤ 96*d := by linarith only [hi]
    have hy := hg.cap d hd
    exact change_long hm.1 hi hh.le ⟨hy.1,hy.2.2⟩ hn
      (fun _ hj => sample_moment_error ht hg hm hv (by omega))
  rename_i hh
  rw [long_end _ _ _ (le_of_not_gt hh),sub_self,abs_zero]
  unfold farCost
  positivity

def discreteValue (m n : ℕ) (F : ℝ → ℝ) (α : ℤ)
    (i : Fin 7) (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :=
  let d := Limit.angle (2^i.val*x)
  let q := adaptive (Limit.angle_phase (Limit.angle_ge i.val hx)) (band_floor i hx)
  q.eval (evalDensity snapped m F d) + sampledLong m n F d + gain m d (F d)*target m α

theorem discrete_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hn : n ≤ 29) (α : ℤ) (i : Fin 7) (hx : x ∈ Icc (1:ℝ) 2) :
    |adjusted m n F α (Limit.angle (2^i.val*x)) - discreteValue m n F α i x hx| ≤ 2101/10^21 := by
  have hd := Limit.angle_phase (Limit.angle_ge i.val hx)
  have ha := band_floor i hx
  have hu := adaptive_accuracy ht hg hm hd ha
  have hv := sampled_long_error ht hg hm hd ha hn
  simp only [separated hm.1 hg hd,discreteValue,add_sub_add_right_eq_sub]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hu hv).trans (by norm_num [farCost]))

end
end VortexM2.BoundaryLog
