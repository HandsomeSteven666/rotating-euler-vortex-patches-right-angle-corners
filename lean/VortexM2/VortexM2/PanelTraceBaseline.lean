import VortexM2.PanelTraceNumbers

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem span_large (hl : 5 ≤ L) : spanL L = 1/2^14 := by
  have hp : 32 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 4 ≤ L-1 by linarith only [hl]))
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 4)
  have he : Limit.angle L ≤ 1/8 := by
    rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [hp,Real.pi_lt_four]
  rw [spanL,aperture,if_pos he]
  norm_num

def referenceEdge (j : ℕ) : ℝ :=
  if j ≤ 2621444 then 1+(j:ℝ)/655361 else 5+((j:ℝ)-2621444)/10241

theorem edge_initial (hj : j < 2621444) :
    referenceEdge (j+1)-referenceEdge j = 1/655361 := by
  rw [referenceEdge,referenceEdge,if_pos (by omega),if_pos (by omega)]
  push_cast
  ring

theorem edge_final (hj : 2621444 ≤ j) :
    referenceEdge j = 5+((j:ℝ)-2621444)/10241 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    norm_num [referenceEdge]
  exact if_neg (not_le.mpr h)

theorem edge_jump (hj : 2621444 ≤ j) :
    referenceEdge (j+1)-referenceEdge j = 1/10241 := by
  rw [edge_final (by omega),edge_final hj]
  push_cast
  ring

theorem edge_mono : Monotone referenceEdge := by
  apply monotone_nat_of_le_succ
  intro j
  apply sub_nonneg.mp
  rcases lt_or_ge j 2621444 with h|h
  · rw [edge_initial h];norm_num
  rw [edge_jump h];norm_num

def baseline : Grid 1 128 where
  count := 3881087
  edge := referenceEdge
  start := by norm_num [referenceEdge]
  stop := by norm_num [referenceEdge]
  order := edge_mono

theorem baseline_narrow : Narrow baseline := by
  intro i _
  change 5/4*((referenceEdge (i+1)-referenceEdge i)/2) <
    spanL (referenceEdge i+(referenceEdge (i+1)-referenceEdge i)/2)
  rcases lt_or_ge i 2621444 with h|h
  · rw [edge_initial h]
    exact lt_of_lt_of_le (by norm_num) (span_min _)
  have hs : 5 ≤ referenceEdge i := by
    have hv : (2621444:ℝ) ≤ i := by exact_mod_cast h
    rw [edge_final h]
    linarith only [hv]
  rw [edge_jump h,span_large (by linarith only [hs])]
  norm_num

end
end VortexM2.PanelTrace
