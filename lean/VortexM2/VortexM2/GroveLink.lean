import VortexM2.GroveWindows

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Sap (knot)

theorem approx_end (m j : ℕ) : approx m Real.pi j = 0 := by
  cases j with
  | zero => simp [approx,Sap.zero]
  | succ n =>
    rw [approx]
    split
    next hn => rw [Sap.bank_start m (by omega),mul_zero]
    next => rfl

theorem sum_end (m : ℕ) (u : ℂ) (n : ℕ) :
    combine (width m Real.pi) u (approx m Real.pi) n = 0 := by
  induction n with
  | zero => rw [combine,approx_end,mul_zero]
  | succ n ih => simp only [combine,ih,approx_end,mul_zero,add_zero]

theorem value_closed (hh : 96*d ≤ Real.pi) (m : ℕ) (F : ℝ → ℝ) :
    longValue m F d =
      (m:ℝ)/d^2*combine (width m (96*d)) (mfoldPolarPoint m d (F d)) (approx m (96*d)) 24 := by
  rw [longValue]
  rcases hh.eq_or_lt with he|he
  · rw [if_neg (not_lt.mpr he.ge),he,sum_end,mul_zero]
  · rw [if_pos he]

def point (m : ℕ) (F : ℝ → ℝ) (L : ℝ) :=
  mfoldPolarPoint m (Limit.angle L) (F (Limit.angle L))

def motion (m : ℕ) (F : ℝ → ℝ) (L : ℝ) :=
  unitStep (width m (96*Limit.angle L)) (point m F L)

theorem link (hk : k < 10) (hs : span L ∈ Icc (knot k) (knot (k+1))) (m : ℕ) :
    approx m (96*Limit.angle L) = seq m (96*Limit.angle L) (vec m k (span L)) := by
  funext j
  cases j with
  | zero => rfl
  | succ n =>
    rw [approx,seq,vec]
    split
    next hn =>
      rw [Sap.bank,Sap.roll_eq m (by omega : n < 19) (by rw [time_phase];exact hs) hk le_rfl,
        time_phase]
    next => rw [mul_zero]

theorem far_eq (hm : 2 ≤ m) (hk : k < 10) (hl : splitAt ≤ L)
    (hs : span L ∈ Icc (knot k) (knot (k+1))) (F : ℝ → ℝ) :
    longValue m F (Limit.angle L) =
      far m k (span L) (96*Limit.angle L) (motion m F L) (point m F L) := by
  have hd : 0 < Limit.angle L := by unfold Limit.angle;positivity
  have hh : 96*Limit.angle L ≤ Real.pi := by
    rw [phase,angle]
    exact mul_le_of_le_one_right Real.pi_pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hl)))
  rw [value_closed hh,link hk hs]
  have hx (j : ℕ) : seq m (96*Limit.angle L) (vec m k (span L)) (j+1) =
      96*Limit.angle L*vec m k (span L) j := rfl
  rw [scaled_eq hm hd hx,trim]
  rfl

end
end VortexM2.Grove
