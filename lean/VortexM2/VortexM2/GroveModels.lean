import VortexM2.GroveLink

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace
open Graded (edge place table windows)
open Sap (knot)
variable {α : ℤ}

def common (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (i : ℕ) (x : ℝ) :=
  table m i x + 576*(motion m F (place i x)).im^2*target m α

def joined (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (i k : ℕ) (x : ℝ) :=
  let L := place i x
  common m F α i x + far m k (span L) (96*Limit.angle L) (motion m F L) (point m F L)

/-- The first three short windows precede the far integral. The other
seven meet sixteen time intervals, allowing either value at a join. -/
structure Fit (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  early : ∀ i < 3, ∀ x ∈ Icc (-1:ℝ) 1, |common m F α i x| ≤ c*place i x
  late : ∀ i ∈ Ico 3 10, ∀ k ∈ Icc (range i).1 (range i).2, ∀ x ∈ Icc (-1:ℝ) 1,
    span (place i x) ∈ Icc (knot k) (knot (k+1)) → |joined m F α i k x| ≤ c*place i x

theorem Fit.direct (hm : m ∈ Icc 2 3) (hf : Fit m F α c) : Direct m F α c := by
  intro i hi x hx
  have hp := in_window i hx
  have hl : place i x ∈ Icc (1:ℝ) 128 := locate_mem windows hi hx
  have hd := (Limit.angle_phase hl.1).1
  have he : raw m F α i x =
      common m F α i x + longValue m F (Limit.angle (place i x)) := by
    rw [raw,common,motion,point,gain_eq hm.1 hd,add_right_comm]
  rw [he]
  rcases lt_or_ge i 3 with hu|hu
  · have ha : place i x ≤ splitAt := hp.2.trans (Graded.edge_order
      (show i+1 ≤ 3 by omega))
    rw [longValue,if_neg (mt has_far.mp (not_lt.mpr ha)),add_zero]
    exact hf.early i hu x hx
  have ha : splitAt ≤ place i x := (Graded.edge_order hu).trans hp.1
  have hb : span (place i x) ∈ Icc (knot 0) (knot 10) := by
    refine ⟨sub_nonneg.mpr ha,?_⟩
    rw [show knot 10 = 128 by norm_num [knot],span]
    linarith only [hl.2,split_range.1]
  obtain ⟨k,hk,hs⟩ := edge_hit knot (by decide : 0 < 10) hb
  rw [far_eq hm.1 hk ha hs]
  exact hf.late i ⟨hu,hi⟩ k (pair_range hu hi hk hp hs) x hx hs

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Nodes m F
  before : Before m F
  remote : Test m F
  fit : Fit m F α c

theorem two (hc : Boxes.Second) (h : Models 2 initialNewtonProfile Boxes.u2 (5/10^13)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  have hm : 2 ∈ Icc (2:ℕ) 3 := ⟨le_rfl,by decide⟩
  exact bands (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2) hm
    (mean2 hc) (close h.nodes h.before Bough.middle_two Crown.last_two)
    h.remote (h.fit.direct hm) (by norm_num [residualCap]) (by norm_num [residualCap])

theorem three (hc : Boxes.Third) (h : Models 3 Solo.F Boxes.u3 (2/10^9)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  have hm : 3 ∈ Icc (2:ℕ) 3 := ⟨by decide,le_rfl⟩
  exact bands (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3) hm
    (mean3 hc) (close h.nodes h.before Bough.middle_three Crown.last_three)
    h.remote (h.fit.direct hm) (by norm_num) (by norm_num)

end
end VortexM2.Grove
