import VortexM2.RankMix

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

variable {B : ℝ}

theorem Mass.op (h : Mass R B) (hi : Valid R)
    (he : ∀ f x, (T f).1 x = pair (R x) f) : ‖T‖ ≤ B := by
  have hb : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans (h zeroPhase)
  apply T.opNorm_le_bound hb
  intro f
  apply (ContinuousMap.norm_le (T f).1 (mul_nonneg hb (norm_nonneg f))).mpr
  intro x
  rw [Real.norm_eq_abs,he]
  exact (pairing (hi x) f).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

namespace Factors
variable (p : Factors r)

/-- Each corrected source function is shared by every target angle. -/
def coeff (R : Rows) (i : Fin r) (s : ℝ) := p.v i s + mix R (p.v i) s

def error (R : Rows) (x : PhaseInterval) (s : ℝ) : ℝ :=
  R x s + ∑ i, (p.u i).1 x * p.coeff R i s

theorem coeff_int (hj : Joint R) (hr : Valid R) (hb : Mass R B) (i : Fin r) :
    Integrable (p.coeff R i) phaseMeasure :=
  (p.iv i).add (prod_int hj hr hb (p.iv i)).integral_prod_right

theorem error_int (hj : Joint R) (hr : Valid R) (hb : Mass R B) : Valid (p.error R) :=
  fun x => (hr x).add (integrable_finset_sum _ fun i _ =>
    (p.coeff_int hj hr hb i).const_mul ((p.u i).1 x))

theorem error_row (hj : Joint R) (hr : Valid R) (hb : Mass R B)
    (he : ∀ f x, (T f).1 x = pair (R x) f) (f : WeightedBanach) (x : PhaseInterval) :
    ((- (identity - (identity + p.U.comp p.W).comp (identity + T))) f).1 x =
      pair (p.error R x) f := by
  let L := fun i s => (p.u i).1 x * p.coeff R i s
  have hl : ∀ i, Integrable (L i) phaseMeasure := fun i =>
    (p.coeff_int hj hr hb i).const_mul ((p.u i).1 x)
  have hh (i : Fin r) : pair (L i) f = (p.u i).1 x * pair (p.v i) (f + T f) := by
    have hi := prod_int hj hr hb (p.iv i)
    have hc : Integrable (mix R (p.v i)) phaseMeasure := hi.integral_prod_right
    unfold L
    rw [pair_const]
    unfold coeff
    rw [pair_add (p.iv i) hc,mix_row hi he]
    exact congrArg ((p.u i).1 x * ·) (map_add (functional (p.iv i)) f (T f)).symm
  change -(f.1 x - (f.1 x + (T f).1 x + ((p.U.comp p.W) (f+T f)).1 x)) =
    pair (fun s => R x s + ∑ i, L i s) f
  rw [pair_add (hr x) (integrable_finset_sum _ fun i _ => hl i),pair_sum hl,
    he,p.row]
  unfold kernel
  rw [pair_sum (K := fun i s => (p.u i).1 x * p.v i s) (fun i => (p.iv i).const_mul _)]
  simp_rw [hh,pair_const]
  abel

end Factors

end
end VortexM2.Rank
