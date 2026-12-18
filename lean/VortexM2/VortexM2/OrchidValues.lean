import VortexM2.OrchidMatch

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {q : Tile} {b₀ : Bank}

theorem mode_value (h : Match q i j k) (hc : Valid m i j k q b₀) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : q.chart.time y = L-1) (hk : Grove.span L ∈ Icc (knot k) (knot (k+1))) (hn : n < 10) :
    |Grove.vec m k (Grove.span L) n-modes b₀ y n| ≤ Pollen.eps := by
  rw [Grove.vec,if_pos hn,Sap.curve,Sap.segment,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,one_div,
    inv_mul_eq_div]
  exact (sample_value h (hc.mode n hn) hy ht hk).trans (by norm_num [Pollen.eps])

theorem width_value (hm : m ∈ Icc 2 3) (hk : k < 10) (h : Match q i j k)
    (hc : Valid m i j k q b₀) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = L-1)
    (hs : Grove.span L ∈ Icc (knot k) (knot (k+1))) :
    |BoundaryLog.width m (96*Limit.angle L)-BoundaryLog.width m (image b₀.freq y)| ≤
      Pollen.eps := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hf : |frequency k (Grove.span L)-image b₀.freq y| ≤ 1/2^81 :=
    sample_value h hc.freq hy ht hs
  rw [Grove.phase,BoundaryLog.width,BoundaryLog.width,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (4:ℝ)*m),abs_sub_comm]
  refine (div_le_self (abs_nonneg _) (by linarith only [hp])).trans ?_
  rw [abs_sub_comm] at hf
  exact (abs_sub_le _ _ _).trans ((add_le_add hf (Stem.frequency_bound hk hs)).trans
    (by norm_num [Pollen.eps]))

theorem sine_value (hk : k < 10) (h : Match q i j k) (hc : Valid m i j k q b₀)
    (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = L-1)
    (hs : Grove.span L ∈ Icc (knot k) (knot (k+1))) :
    |Sap.zero m (96*Limit.angle L)-(-2*image b₀.sine y)| ≤ Pollen.eps := by
  rw [Grove.phase]
  have hh := hc.sine
  rw [sinTest] at hh
  by_cases he : m = 2
  · rw [if_pos he] at hh
    have ht' : |(Stem.vector 2 0 k (Grove.span L)).im-image b₀.sine y| ≤ 1/2^81 :=
      sample_value h hh hy ht hs
    refine (abs_sub_le _ (Pollen.sampledSin m k (Grove.span L)) _).trans
      ((add_le_add (Pollen.sine hk hs m) le_rfl).trans ?_)
    rw [Pollen.sampledSin,if_pos he,← mul_sub,abs_mul,abs_neg,abs_of_pos
      (by norm_num : (0:ℝ) < 2),Pollen.eps]
    linarith only [ht']
  rw [if_neg he,decide_eq_true_eq] at hh
  rw [Sap.zero,if_neg he,hh]
  rw [Calyx.image,show row 0 = [] from rfl,terms,Polynomial.eval_zero]
  norm_num [Pollen.eps]

theorem motion_value (hp : Pollen.Profile m F) (hj : j < 10) (h : Match q i j k)
    (hc : Valid m i j k q b₀) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = L-1)
    (hs : L-1 ∈ Icc (knot j) (knot (j+1))) :
    ‖-Grove.motion m F L-rotation b₀ y‖ ≤ Pollen.eps ∧ ‖rotation b₀ y‖ ≤ 1 := by
  have he := rotation_value h hc hy ht
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Pollen.moving hp hj hs) he).trans (by norm_num [Pollen.eps])),?_⟩
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add (Pollen.unit_estimate hp.order hj hs) he).trans (by norm_num))

end
end VortexM2.Orchid
