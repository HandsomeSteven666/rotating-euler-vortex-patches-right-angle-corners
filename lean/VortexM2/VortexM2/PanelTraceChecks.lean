import VortexM2.PanelTracePartition

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ} {η ε : ℝ}

def Checks (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∃ q : Grid 1 128, ∀ i < q.count, ∃ n ∈ Ioc 0 512, ∃ B : ℝ,
    TracePanel.Extension unitAnnulus B (normalized m F α ∘ locate (q.edge i) (q.width i)) ∧
      spectrum n (probe m F α ∘ locate (q.edge i) (q.width i)) + 32*noise + 8*B/2^n ≤ η

theorem checked (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checks m F α η) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L| ≤ η := by
  obtain ⟨q,hq⟩ := hc
  obtain ⟨i,hi,x,hx,rfl⟩ := PanelTrace.cover q hl
  obtain ⟨n,hn,B,ha,hb⟩ := hq i hi
  exact PanelTrace.extend (x:=x) (F:=normalized m F α ∘ locate (q.edge i) (q.width i))
    (G:=probe m F α ∘ locate (q.edge i) (q.width i)) ha hn
    (fun j _ => probe_error (L:=locate (q.edge i) (q.width i) (RootGrid.node n j)) ht hg hm α (locate_mem q hi (RootGrid.node_mem n j))) hb hx

theorem certify (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack) (hc : Checks m F α η)
    (hb : slack ≤ (ε-η)*12) : Primitive.Bands m F ε := by
  intro i x hx
  have hl := panel_range i hx
  have hs := correct_cap hm.1 hg (Limit.angle_phase hl.1) ha
  have hh := checked ht hg hm hc hl
  have hu := zero_lt_one.trans_le hl.1
  rw [normalized,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*((2:ℝ)^i.val*x)),
    div_le_iff₀ (by positivity)] at hh
  have hp : 0 ≤ ε-η := by unfold slack at hb;linarith only [hb]
  have he : 12 ≤ 4*Real.pi*((2:ℝ)^i.val*x) :=
    le_trans (by linarith only [Real.pi_gt_three] : 12 ≤ 4*Real.pi)
      (le_mul_of_one_le_right (by positivity) hl.1)
  have hv := hb.trans (mul_le_mul_of_nonneg_left he hp)
  dsimp only
  exact le_trans (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hs))
    (by linarith only [hv,hh])

theorem checks_two (h : Boxes.Second)
    (hc : Checks 2 initialNewtonProfile Boxes.u2 (213/10^15)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact certify (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ (mean2 h) hc (by norm_num [slack,residualCap])

theorem checks_three (h : Boxes.Third)
    (hc : Checks 3 Solo.F Boxes.u3 (239/10^12)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact certify (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ (mean3 h) hc (by norm_num [slack])

end
end VortexM2.PanelTrace
