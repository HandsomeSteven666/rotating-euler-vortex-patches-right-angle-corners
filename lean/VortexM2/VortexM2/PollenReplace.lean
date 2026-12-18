import VortexM2.PollenBudget

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (span motion vec)
variable {α : ℤ}

theorem unit_estimate (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖estimate m i t‖ ≤ 1/6 := by
  rw [estimate,norm_div,Complex.norm_conj]
  norm_num
  linarith only [Petal.vector_bound hm hi ht]

theorem unit_motion (hp : Profile m F) (hi : i < 10) (ht : L-1 ∈ Icc (knot i) (knot (i+1))) :
    ‖-motion m F L‖ ≤ 1 := by
  refine (norm_le_norm_add_norm_sub' _ (estimate m i (L-1))).trans ?_
  linarith only [moving hp hi ht,unit_estimate hp.order hi ht]

theorem motion_gap (hp : Profile m F) (hi : i < 10) (ht : L-1 ∈ Icc (knot i) (knot (i+1))) :
    ‖-motion m F L-estimate m i (L-1)‖ ≤ eps :=
  (moving hp hi ht).trans (by norm_num [eps])

theorem width_size (hm : m ∈ Icc 2 3) (hk : k < 10)
    (hs : s ∈ Icc (knot k) (knot (k+1))) :
    |width m (Grove.angle s)| ≤ 1 ∧
    |width m (Grove.angle s)-width m (frequency k s)| ≤ eps := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have ha := (Mask.near (Sepal.time_domain hk hs)).domain
  have hu : (1:ℝ) ≤ 4*m := by linarith only [hp]
  unfold width
  constructor
  · rw [abs_of_nonneg (div_nonneg ha.1.le (by positivity)),div_le_one (by positivity)]
    linarith only [hp,ha.2,Real.pi_lt_four]
  · rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 4*m),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hu).trans ((Stem.frequency_bound hk hs).trans
      (by norm_num [eps]))

theorem zero_size (m : ℕ) (s : ℝ) : |Sap.zero m s| ≤ 2 := by
  rw [Sap.zero]
  split
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  · norm_num

def tail (m i k : ℕ) (L : ℝ) := sum m (estimate m i (L-1))
  (width m (frequency k (span L))) (sampledSin m k (span L)) (vec m k (span L))

theorem tail_error (hp : Profile m F) (hi : i < 10) (ht : L-1 ∈ Icc (knot i) (knot (i+1)))
    (hk : k < 10) (hs : span L ∈ Icc (knot k) (knot (k+1))) :
    |Grove.far m k (span L) (96*Limit.angle L) (motion m F L) (Grove.point m F L)-
      tail m i k L| ≤ 1/2^48 := by
  rw [collected_real hp.order,Grove.phase,tail]
  have hw := width_size hp.order hk hs
  exact sum_change hp.order (unit_motion hp hi ht)
    ((unit_estimate hp.order hi ht).trans (by norm_num)) (motion_gap hp hi ht)
    hw.1 hw.2 (zero_size _ _) ((sine hk hs m).trans (by norm_num [eps]))
    (fun _ hn => vector_size hp.order hk hs hn) (fun _ _ => by rw [sub_self,abs_zero];norm_num [eps])

end
end VortexM2.Pollen
