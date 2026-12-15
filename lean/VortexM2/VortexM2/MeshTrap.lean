import VortexM2.MeshLevels

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

abbrev Ends := ℕ → ℝ × ℝ

def total (f : Ends) := (∑ n ∈ Finset.range 90, ((f n).1 + (f n).2)) / 75

def line (n : ℕ) (p q y : ℝ) := mix ((y-level n)*(75/2)) p q

theorem line_int (n : ℕ) (p q : ℝ) :
    (∫ y in level n..level (n+1), line n p q y) = (p+q)/75 := by
  have e : line n p q = fun x => (p-(q-p)*(75/2)*level n) + ((q-p)*(75/2))*x := by
    ext x;unfold line mix;ring
  have i : IntervalIntegrable (fun x => x) volume (level n) (level (n+1)) :=
    continuous_id'.intervalIntegrable _ _
  rw [e,intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (i.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id,
    show level (n+1) = 2/75+level n from sub_eq_iff_eq_add.mp (level_step n)]
  ring

def panel (f : Ends) (n : ℕ) := (slab n).indicator (line n (f n).1 (f n).2)
def path (f : Ends) (y : ℝ) := ∑ n ∈ Finset.range 90, panel f n y

theorem panel_int (f : Ends) (h : n < 90) :
    Integrable (panel f n) (heightMeasure roof) ∧
    (∫ y, panel f n y ∂heightMeasure roof) = ((f n).1 + (f n).2)/75 := by
  have hs := segment_ok h
  have hi : Continuous (line n (f n).1 (f n).2) := by unfold line mix;fun_prop
  obtain ⟨h₀,h₁⟩ := Rim.interval hs.1 hs.2.2.1 hs.2.1 (hi.intervalIntegrable _ _)
  exact ⟨h₀,h₁.trans (line_int _ _ _)⟩

theorem path_int (f : Ends) :
    Integrable (path f) (heightMeasure roof) ∧
    (∫ y, path f y ∂heightMeasure roof) = total f := by
  have hi (n : ℕ) (hn : n ∈ Finset.range 90) := (panel_int f (Finset.mem_range.mp hn)).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold path total
  rw [integral_finset_sum _ hi,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ h => (panel_int f (Finset.mem_range.mp h)).2)

theorem path_cell (f : Ends) (h : n < 90) (hy : y ∈ slab n) :
    ∃ t ∈ Icc 0 1, mix t (level n) (level (n+1)) = y ∧
      mix t (f n).1 (f n).2 = path f y := by
  have g := level_step n
  refine ⟨(y-level n)*(75/2),⟨by linarith only [hy.1],by linarith only [hy.2,g]⟩,?_,?_⟩
  · rw [mix,show level (n+1) = 2/75+level n from sub_eq_iff_eq_add.mp g];ring
  unfold path
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h)]
  · exact (indicator_of_mem hy (line n (f n).1 (f n).2)).symm
  intro k _ hk
  exact indicator_of_not_mem (show y ∉ slab k from fun he => hk (unique_slab he hy)) (line k (f k).1 (f k).2)

end
end VortexM2.Mesh
