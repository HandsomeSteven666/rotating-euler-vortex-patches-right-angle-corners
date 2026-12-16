import VortexM2.PanelTraceAdaptive

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ}

def wideEdge (j : ℕ) : ℝ :=
  if j ≤ 1008 then 1+(j:ℝ)/126 else 9+((j:ℝ)-1008)/11

theorem wide_initial (hj : j < 1008) :
    wideEdge (j+1)-wideEdge j = 1/126 := by
  rw [wideEdge,wideEdge,if_pos (by omega),if_pos (by omega)]
  push_cast
  ring

theorem wide_final (hj : 1008 ≤ j) :
    wideEdge j = 9+((j:ℝ)-1008)/11 := by
  rcases hj.eq_or_lt with h|h
  · subst j
    norm_num [wideEdge]
  exact if_neg (not_le.mpr h)

theorem wide_jump (hj : 1008 ≤ j) :
    wideEdge (j+1)-wideEdge j = 1/11 := by
  rw [wide_final (by omega),wide_final hj]
  push_cast
  ring

theorem wide_mono : Monotone wideEdge := by
  apply monotone_nat_of_le_succ
  intro j
  apply sub_nonneg.mp
  rcases lt_or_ge j 1008 with h|h
  · rw [wide_initial h];norm_num
  rw [wide_jump h];norm_num

def layout : Grid 1 128 where
  count := 2317
  edge := wideEdge
  start := by norm_num [wideEdge]
  stop := by norm_num [wideEdge]
  order := wide_mono


def tier (i : ℕ) := if i < 1008 then 0 else 1+(i-1008)/220

theorem layout_feasible {i : ℕ} (hi : i < layout.count) :
    Feasible (layout.edge i) (layout.width i) (tier i) := by
  change i < 2317 at hi
  change Feasible (wideEdge i) (wideEdge (i+1)-wideEdge i) (tier i)
  rcases lt_or_ge i 1008 with h|h
  · rw [wide_initial h,tier,if_pos h]
    refine ⟨by decide,?_,?_⟩
    · rw [wideEdge,if_pos h.le]
      have he : (i:ℝ) ≤ 1007 := by exact_mod_cast (show i ≤ 1007 by omega)
      push_cast
      linarith only [he]
    unfold strideL
    split <;> norm_num
  have hs : 9 ≤ wideEdge i := by
    have hv : (1008:ℝ) ≤ i := by exact_mod_cast h
    rw [wide_final h]
    linarith only [hv]
  rw [wide_jump h]
  refine ⟨by rw [tier,if_neg (not_lt.mpr h)];omega,?_,?_⟩
  · have he : (i:ℝ)+1 ≤ 1008+220*(tier i:ℝ) := by
      exact_mod_cast (show i+1 ≤ 1008+220*tier i by rw [tier,if_neg (not_lt.mpr h)];omega)
    rw [wide_final h]
    linarith only [he]
  rw [strideL,if_pos (by linarith only [hs])]
  norm_num

def layoutNodes : ℕ → ℕ
  | 0 => 0
  | i+1 => layoutNodes i + samples (tier i)

set_option maxRecDepth 12000 in
theorem layout_count : layoutNodes layout.count = 588032 ∧
    3379*layoutNodes layout.count < 512*baseline.count := by decide +kernel

def LayoutTest (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε : ℝ) : Prop :=
  ∀ i < layout.count, spectrum (samples (tier i))
    (probe m F α ∘ locate (layout.edge i) (layout.width i)) ≤ ε

theorem of_layout {ε : ℝ} (h : LayoutTest m F α ε) : Adaptive m F α ε :=
  ⟨layout,fun i hi => ⟨tier i,layout_feasible hi,h i hi⟩⟩

end
end VortexM2.PanelTrace
