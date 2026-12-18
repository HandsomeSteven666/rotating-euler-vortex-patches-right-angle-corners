import VortexM2.GradedData

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

open PanelTrace RootGrid

def table (m i : ℕ) := polynomial (codes m i)

def site (i j : ℕ) := Limit.angle (place i (node 64 j))

def Samples (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < windows.count, ∀ j < 64,
    mesh.LocalBound (density m F (site i j)) (8/10^21) ∧
    |value m F (site i j)-table m i (node 64 j)| ≤ 1/10^21

def Smooth (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < windows.count, Remainder (actual m F i)

theorem samples_from_envelopes (hm : 2 ≤ m) (hf : Bridge.Frame P F M)
    (hv : ∀ i < windows.count, ∀ j < 64,
      Verified (density m F (site i j)) (4/10^21) ∧
        |value m F (site i j)-table m i (node 64 j)| ≤ 1/10^21) :
    Samples m F := by
  intro i hi j hj
  have hd : site i j ∈ Ioc 0 Real.pi :=
    Limit.angle_phase (locate_mem windows hi (node_mem 64 j)).1
  obtain ⟨hg,he⟩ := hv i hi j hj
  refine ⟨?_,he⟩
  rw [show (8:ℝ)/10^21 = 2*(4/10^21) by norm_num]
  exact hg.bound (identity hm hf hd).1

theorem table_error (hm : 2 ≤ m) (hf : Bridge.Frame P F M) (hs : Samples m F)
    (hr : Smooth m F) (hi : i < windows.count) (hx : x ∈ Icc (-1:ℝ) 1) :
    |short m F (Limit.angle (place i x))-table m i x| ≤ 1/10^18 := by
  refine interpolate (length m hi) (hr i hi) ?_ hx
  intro j hj
  obtain ⟨hg,he⟩ := hs i hi j hj
  have hd : site i j ∈ Ioc 0 Real.pi :=
    Limit.angle_phase (locate_mem windows hi (node_mem 64 j)).1
  exact (abs_sub_le _ _ _).trans ((add_le_add (price hm hf hd hg) he).trans (by norm_num))

/-- All interval endpoints may be used from either side. -/
theorem coverage (hl : L ∈ Icc (1:ℝ) 128) :
    ∃ i < windows.count, ∃ x ∈ Icc (-1:ℝ) 1, place i x = L :=
  PanelTrace.cover windows hl

def sharedCost : ℕ := 2*windows.count*64*mesh.count*32*4

theorem reduction : sharedCost = 1966080 ∧ 19590*sharedCost ≤ 38515944320 := by
  decide +kernel

end
end VortexM2.Graded
