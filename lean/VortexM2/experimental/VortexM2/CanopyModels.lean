import VortexM2.LensCounts
import VortexM2.CanopyValue
import VortexM2.PanelTraceModels

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open Relay (Cache)
open PanelTrace VortexM2.Lens
open RootGrid
variable {B : ℝ}

def Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε δ : ℝ) : Prop :=
  ∃ (C : Cache) (r₀ : ℕ → ℤ), Relay.Checked m F C ∧ Checked F r₀ ∧ ∀ i < schedule.count, Fit (VortexM2.Lens.count m i)
    (nodeValue r₀ C m F α ∘ locate (schedule.edge i) (schedule.width i)) ε δ

variable (ht : Atlas.test A = true) (hb : bends A = true) (hu : Disk.audit A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hu hg

theorem models_bound (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hd : 0 ≤ δ) (hc : Models m F α B δ) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L| ≤ B+32*(noise+δ)+1/2^bits m := by
  obtain ⟨C,r₀,hv,hr₀,hc⟩ := hc
  obtain ⟨i,hi,x,hx,rfl⟩ := PanelTrace.cover schedule hl
  have hq := VortexM2.Lens.extension ht hb hg hm ha (schedule.step i) (schedule.left i)
    (loss_fit i) (width_limit i)
  have hn := count_range m hi
  refine fit_bound (x:=x) (F:=normalized m F α ∘ locate (schedule.edge i) (schedule.width i)) hq hn hd (hc i hi) (fun j _ => ?_) (by rw [fit_error]) hx
  exact node_error ht hu hg hm hv hr₀ α (locate_mem schedule hi (node_mem _ _))

theorem models_certify (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hd : 0 ≤ δ) (hc : Models m F α B δ)
    (hs1 : slack ≤ (ε-(B+32*(noise+δ)+1/2^bits m))*12) : Primitive.Bands m F ε := by
  intro i x hx
  have hl := panel_range i hx
  have hs := correct_cap hm.1 hg (Limit.angle_phase hl.1) ha
  have hh := models_bound ht hb hu hg hm ha hd hc hl
  have hu := zero_lt_one.trans_le hl.1
  rw [normalized,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*((2:ℝ)^i.val*x)),
    div_le_iff₀ (by positivity)] at hh
  have hp : 0 ≤ ε-(B+32*(noise+δ)+1/2^bits m) := by unfold slack at hs1;linarith only [hs1]
  have he : 12 ≤ 4*Real.pi*((2:ℝ)^i.val*x) :=
    le_trans (by linarith only [Real.pi_gt_three] : 12 ≤ 4*Real.pi)
      (le_mul_of_one_le_right (by positivity) hl.1)
  have hv := hs1.trans (mul_le_mul_of_nonneg_left he hp)
  generalize B+32*(noise+δ)+1/2^bits m = H at hv hh
  dsimp only
  exact le_trans (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hs))
    (by linarith only [hv,hh])


omit ht hb hu hg

theorem models_two (h : Boxes.Second)
    (hc : Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact models_certify (M:=5*Real.pi) Atlas.test2 bends_two Disk.audit2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ (mean2 h) (by norm_num) hc (by norm_num [slack,noise,residualCap,bits])

theorem models_three (h : Boxes.Third)
    (hc : Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact models_certify (M:=2*Real.pi) Atlas.test3 bends_three Disk.audit3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ (mean3 h) (by norm_num) hc (by norm_num [slack,noise,bits])

end
end VortexM2.Canopy
