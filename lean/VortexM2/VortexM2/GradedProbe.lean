import VortexM2.GradedEnvelope
import VortexM2.ShortFitModels

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

open Relay (Cache longValue long_error)
open PanelTrace
variable {C : Cache} {A : Wall.Poly} {α : ℤ}

def earlyValue (C : Cache) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  let d := Limit.angle L
  (value m F d + longValue C m 24 F d + gain m d (F d)*target m α)/(4*Real.pi*L)

def probe (C : Cache) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  if L < 78 then earlyValue C m F α L else ShortFit.nodeValue C m F α L

/-- Only required at those outer nodes that actually use the new rule. -/
def Guard (m : ℕ) (F : ℝ → ℝ) (L : ℝ) :=
  L < 78 → mesh.LocalBound (density m F (Limit.angle L)) (1/10^18)

theorem guard_of_envelope (hm : 2 ≤ m) (hf : Bridge.Frame P F M) (hl : 1 ≤ L)
    (hv : Verified (density m F (Limit.angle L)) (5/10^19)) : Guard m F L := by
  intro _
  rw [show (1:ℝ)/10^18 = 2*(5/10^19) by norm_num]
  exact hv.bound (identity hm hf (Limit.angle_phase hl)).1

theorem early_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Relay.Checked m F C) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128)
    (hv : mesh.LocalBound (density m F (Limit.angle L)) (1/10^18)) :
    |normalized m F α L - earlyValue C m F α L| ≤ noise := by
  have huv : 0 < L := zero_lt_one.trans_le hl.1
  have hd := Limit.angle_phase hl.1
  have he := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hh : Real.log (Real.pi/Limit.angle L) = L-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at he
  have hp := price hm.1 hg hd hv
  have hr := long_error ht hg hm hc hd (height_floor hl.2) (le_rfl : 24 ≤ 24)
  rw [normalized,earlyValue]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*L),div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ (adjusted m 24 F α (Limit.angle L)) _).trans
    ((add_le_add he ?_).trans (noise_bound hm.2 hl.1))
  rw [BoundaryLog.separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hp hr).trans (by norm_num [farCost]))

theorem output_error (ht : Atlas.test A = true) (hu : Disk.audit A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (hc : Relay.Checked m F C) (hs : ShortFit.Checked m F) (α : ℤ)
    (hl : L ∈ Icc (1:ℝ) 128) (hv : Guard m F L) :
    |normalized m F α L - probe C m F α L| ≤ noise := by
  rw [probe]
  split
  · next h => exact early_error ht hg hm hc α hl (hv h)
  exact ShortFit.output_error ht hu hg hm hc hs α hl

end
end VortexM2.Graded
