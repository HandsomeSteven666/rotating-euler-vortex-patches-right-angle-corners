import VortexM2.ShortFitCertificate
import VortexM2.CanopyShort
import VortexM2.RelayValue

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

open BoundaryLog Bridge
open Reach (grid grid_cover)
open Canopy (carry table_error)

def shortValue (m : ℕ) (F : ℝ → ℝ) (L : ℝ) (hl : 1 ≤ L) :=
  if 78 ≤ L then value (formula m) (Canopy.parameter L) else
    (grid (Limit.angle_phase hl)).eval (Wing.fast m F (Limit.angle L))

theorem short_error (ht : Disk.audit A = true) (hg : Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F) (hl : L ∈ Icc (1:ℝ) 128)
    (ha : 1/2^300 ≤ Limit.angle L/2^100) :
    |(grid (Limit.angle_phase hl.1)).eval (shortDensity m F (Limit.angle L)) -
      shortValue m F L hl.1| ≤ logCost := by
  rw [shortValue]
  split
  · next hv =>
    have hn : L ∈ Icc (78:ℝ) 128 := ⟨hv,hl.2⟩
    have hh := Tangent.after_78 hv
    have he := carry hm hg (Limit.angle_phase hl.1) hh ha
    exact (abs_sub_le _ _ _).trans ((add_le_add he
      ((abs_sub_le _ _ _).trans (add_le_add (table_error ht hg hn) (certificate hc hn)))).trans
        (by unfold logCost;linarith only [hh]))
  exact Wing.fast_error hm hg (Limit.angle_phase hl.1) _

open Relay (Cache longValue long_error)
open PanelTrace
variable {C : Cache}

def nodeValue (C : Cache) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let d := Limit.angle L
    (shortValue m F L h.1 + longValue C m 24 F d + gain m d (F d)*target m α) /
      (4*Real.pi*L)
  else 0

theorem approximation_error (ht : Atlas.test A = true) (hu : Disk.audit A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Relay.Checked m F C) (hfit : Checked m F) (α : ℤ) (hL : L ∈ Icc (1:ℝ) 128) :
    let d := Limit.angle L
    |adjusted m 24 F α d - (shortValue m F L hL.1 + longValue C m 24 F d +
      gain m d (F d)*target m α)| ≤ 2101/10^21 := by
  let d := Limit.angle L
  have hd := Limit.angle_phase hL.1
  have ha := height_floor hL.2
  dsimp only
  have hr := Grids.rule_error _ hm.1 hg hd (grid_cover ht hg hm hd ha)
  have hl := long_error ht hg hm hc hd ha (le_rfl : 24 ≤ 24)
  rw [BoundaryLog.separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (removed hm hg hd)
      ((abs_sub_le _ _ _).trans (add_le_add hr (short_error hu hg hm hfit hL ha))))) hl).trans
      (by norm_num [farCost,trimCost,ruleCost,logCost]))

theorem output_error (ht : Atlas.test A = true) (hu : Disk.audit A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Relay.Checked m F C) (hfit : Checked m F) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L - nodeValue C m F α L| ≤ noise := by
  have hv : 0 < L := zero_lt_one.trans_le hl.1
  have hd := Limit.angle_phase hl.1
  have he := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hh : Real.log (Real.pi/Limit.angle L) = L-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at he
  rw [normalized,nodeValue,dif_pos hl]
  dsimp only
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*L),div_le_iff₀ (by positivity)]
  exact (abs_sub_le _ _ _).trans ((add_le_add he
    (approximation_error ht hu hg hm hc hfit α hl)).trans (noise_bound hm.2 hl.1))

end
end VortexM2.ShortFit
