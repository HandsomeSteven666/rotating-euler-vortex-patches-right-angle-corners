import VortexM2.MeshTrap

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def sample (i j k n : ℕ) := weight 4 (level n) * score (node i) (node j) (level n) (node k)

def CheckedPair (i j : ℕ) : Prop :=
  ∃ f : Ends, total f ≤ -69/1000 ∧
    ∀ n < 90, ∀ k ≤ 48, inside i j n k →
      sample i j k n ≤ (f n).1 ∧ sample i j k (n+1) ≤ (f n).2

/-- Only endpoint comparisons remain. The grid includes the diagonal and both sides of each cut. -/
def Tests : Prop := ∀ i ≤ 47, ∀ j, i ≤ j → j ≤ 48 → CheckedPair i j

theorem tests_grid (h : Tests) : AngularGrid (-53/1000) := by
  intro i hi j hl hu
  obtain ⟨f,hf,hh⟩ := h i hi j hl hu
  obtain ⟨hp,he⟩ := path_int f
  obtain ⟨hv,hc⟩ := verticalCost_le
  refine ⟨fun y => path f y + verticalCost y,hp.add hv,?_,?_⟩
  · rw [integral_add hp hv,he]
    linarith only [hf,hc]
  filter_upwards [Rim.regular] with y hy
  intro k hk hr
  obtain ⟨n,hn,hs⟩ := find_slab (m := 90) (y := y) (by rw [top];exact ⟨hy.1,hy.2.1.le⟩)
  obtain ⟨t,ht,h₀,h₁⟩ := path_cell f hn hs
  have ha := hh n hn k hk (slab_range hy hs hr)
  have hb := height_error ht (level_step n) h₀ (segment_ok hn)
    ⟨node_nn k,node_le hk⟩ (node i) (node j)
  exact hb.trans (add_le_add_right ((mix_mono ht ha.1 ha.2).trans_eq h₁) _)

theorem strips (h : Tests) : Fourth.Strips := Rim.strips (interior (tests_grid h))

theorem four (h : Tests) : ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω :=
  Fourth.four_of_strips (strips h)

#print axioms four

end
end VortexM2.Mesh
