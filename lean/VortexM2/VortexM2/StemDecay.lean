import VortexM2.StemAngle

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {D : ℝ → ℝ}

theorem one_side (hf : ∀ t, HasDerivAt F (D t) t)
    (hs : a ≤ b)
    (hi : c*Real.exp (-a)-F a ≤ e)
    (he : ∀ t ∈ Icc a b, -(D t+F t) ≤ e) :
    c*Real.exp (-b)-F b ≤ e := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hd (t : ℝ) : HasDerivAt (fun y => Real.exp y*(F y+e))
      (Real.exp t*(D t+F t+e)) t := by
    convert (Real.hasDerivAt_exp t).mul ((hf t).add_const e) using 1
    ring
  have hm : MonotoneOn (fun y => Real.exp y*(F y+e)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Real.continuous_exp.mul
      (hc.add continuous_const)).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [he t (interior_subset ht)])
  have hh := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  rw [sub_le_iff_le_add',Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos a),
    mul_comm] at hi
  rw [sub_le_iff_le_add',Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos b),mul_comm]
  exact hi.trans hh

theorem compare (hf : ∀ t, HasDerivAt F (D t) t) (hs : a ≤ b)
    (hi : |F a-c*Real.exp (-a)| ≤ e)
    (he : ∀ t ∈ Icc a b, |D t+F t| ≤ e) :
    |F b-c*Real.exp (-b)| ≤ e := by
  have hv := abs_le.mp hi
  have hl := one_side hf hs (c:=c) (e:=e) (by linarith only [hv.1])
    (fun t ht => by linarith only [(abs_le.mp (he t ht)).1])
  have hneg (t : ℝ) : HasDerivAt (fun s => -F s) (-D t) t := (hf t).neg
  have hu := one_side hneg hs (c:=-c) (e:=e) (by linarith only [hv.2])
    (fun t ht => by linarith only [(abs_le.mp (he t ht)).2])
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

theorem decay_step (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (he : 1/2^105 ≤ e) (ha : |frequency i (knot i)-Grove.angle (knot i)| ≤ e) :
    |frequency i t-Grove.angle t| ≤ e := by
  refine compare (derive (coeff i) i) ht.1 ha ?_
  exact fun s hs => (angle_residual hi ⟨hs.1,hs.2.trans ht.2⟩).trans he

theorem accumulate (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |frequency i t-Grove.angle t| ≤ ((i:ℝ)+1)/2^105 := by
  refine decay_step hi ht (by linarith only [Nat.cast_nonneg (α:=ℝ) i]) ?_
  induction i generalizing t with
  | zero =>
    have he := freq_join (by decide : 0 < 10)
    rw [start,if_pos rfl] at he
    rw [Grove.angle,knot,neg_zero,Real.exp_zero,mul_one]
    exact (abs_sub_le _ _ _).trans ((add_le_add he link_pi).trans (by norm_num))
  | succ i ih =>
    have hu : i < 10 := by omega
    have hv : knot (i+1) ∈ Icc (knot i) (knot (i+1)) :=
      ⟨Sap.knot_mono.monotone (by omega),le_rfl⟩
    have hj := freq_join hi
    rw [start,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,
      ← right (coeff i) i] at hj
    have hh := decay_step hu hv (by linarith only [Nat.cast_nonneg (α:=ℝ) i] :
      1/2^105 ≤ ((i:ℝ)+1)/2^105) (ih hu hv)
    rw [Nat.cast_succ]
    exact (abs_sub_le _ _ _).trans ((add_le_add hj hh).trans (by linarith))

theorem frequency_bound (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |frequency i t-Grove.angle t| ≤ 1/2^101 := by
  have hh : (i:ℝ) < 10 := by exact_mod_cast hi
  exact (accumulate hi ht).trans (by linarith only [hh])

end
end VortexM2.Stem
