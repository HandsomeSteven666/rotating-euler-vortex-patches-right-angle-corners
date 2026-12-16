import VortexM2.OrbitDistance
import VortexM2.GlobalQBlocks

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

def eps : ℝ := 1/2^78
def noise (s : ℝ) := eps*s^2

theorem ep : 0 < eps := by unfold eps; positivity

theorem range (hs : s ∈ Icc Tail.cut Real.pi) : s ∈ Ioc 0 Real.pi :=
  ⟨Bridge.pc.trans_le hs.1,hs.2⟩

theorem tiny (hs : s ∈ Icc Tail.cut Real.pi) : 1/2^206 ≤ noise s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Bridge.pc.le hs.1 2) ep.le)
  norm_num [eps,Tail.cut]

theorem small (hs : s ∈ Ioc 0 Real.pi) : noise s ≤ 16*eps := by
  rw [noise,mul_comm eps]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hs.1.le
    (hs.2.trans Real.pi_lt_four.le) 2).trans (by norm_num)) ep.le

theorem relative_cost (hs : s ∈ Icc Tail.cut Real.pi) :
    s*(1/2^195) + 1/(Fine.scale:ℝ) ≤ noise s/16 := by
  have h₁ : s*(1/2^195) ≤ noise s / 32 := by
    rw [noise,pow_two,mul_comm eps,mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [eps,Tail.cut] :
      (1:ℝ)/2^195 ≤ Tail.cut*eps/32)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs.1 ep.le) (by norm_num)))
      (range hs).1.le
  have h₂ : 1/(Fine.scale:ℝ) ≤ noise s/32 :=
    (by norm_num [Fine.scale] : (1:ℝ)/Fine.scale ≤ (1/2^206)/32).trans
      (div_le_div_of_nonneg_right (tiny hs) (by norm_num))
  linarith only [h₁,h₂]

theorem raw_height {P : ℝ → ℝ} {A : Wall.Poly} (hg : Bridge.Frame P F y)
    (hs : s ∈ Icc Tail.cut Real.pi) (hn : GlobalQ.Close s n)
    (he : |mellinQ P (centerZ s) - GlobalQ.evaluate A (GlobalQ.index n)| ≤ 1/2^197) :
    |F s - GlobalQ.height A n| ≤ noise s/16 :=
  (abs_sub_le _ _ _).trans ((add_le_add (GlobalQ.graph hg (range hs) hn he)
    (GlobalQ.gr_floor _ _)).trans (relative_cost hs))

end
end VortexM2.Orbit
