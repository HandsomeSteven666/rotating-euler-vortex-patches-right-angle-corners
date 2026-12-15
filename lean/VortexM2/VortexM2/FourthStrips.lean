import VortexM2.FourthBalance

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

/-- At heights other than the two tests only these three ranges occur. -/
def rangeAt (a b y : ℝ) :=
  if y < low then Icc 0 a else if y < high then Icc a b else Icc b Real.pi

def Strips : Prop :=
  ∀ a ∈ Ioc 0 Real.pi, ∀ b ∈ Icc a Real.pi, ∃ f : ℝ → ℝ,
    Integrable f (heightMeasure roof) ∧ (∫ y, f y ∂heightMeasure roof) ≤ 0 ∧
    ∀ᵐ y ∂heightMeasure roof, ∀ r ∈ rangeAt a b y, weight 4 y * balance a b y r ≤ f y

theorem section_mem (hg : G ∈ profiles) (ha : a ∈ Ioc 0 Real.pi) (hb : b ∈ Ioc 0 Real.pi)
    (hl : Cut G a low) (hu : Cut G b high) (hx : low ≠ y) (hz : high ≠ y) :
    cutHeight G y ∈ rangeAt a b y := by
  have hr := (layer_cut 4 hg.2 roof y).1
  unfold rangeAt
  split
  · rename_i h
    exact ⟨hr.1,Vertical.below ha hl h⟩
  rename_i h
  split
  · rename_i h'
    exact ⟨Vertical.above ha hl (lt_of_le_of_ne (le_of_not_gt h) hx),Vertical.below hb hu h'⟩
  rename_i h'
  exact ⟨Vertical.above hb hu (lt_of_le_of_ne (le_of_not_gt h') hz),hr.2⟩

theorem compare (hc : Strips) (hg : G ∈ profiles) :
    potential 4 G Real.pi roof ≤
      potential 4 G (cutHeight G low) low + potential 4 G (cutHeight G high) high := by
  obtain ⟨ha,hl,_⟩ := Lift.at_level cone hg (by norm_num [low] : 0 < low)
  obtain ⟨hb,hu,_⟩ := Lift.at_level cone hg (by norm_num [high] : 0 < high)
  have hab := Vertical.below hb hu (by norm_num [low,high] : low < high)
  obtain ⟨f,hf,hs,hh⟩ := hc _ ha _ ⟨hab,hb.2⟩
  obtain ⟨hi,he⟩ := aggregate hg ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩
  rw [← sub_nonpos,he]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hf' : (∫ y, 2*f y ∂heightMeasure roof) ≤ 0 := by
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos two_pos.le hs
  apply le_trans _ hf'
  apply integral_mono_ae hi (hf.const_mul _)
  have hn (t : ℝ) : ∀ᵐ y ∂heightMeasure roof, y ≠ t := ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hh,hn roof,hn low,hn high,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 roof) measurableSet_Ioc]
    with y hy hr hx hz h
  rw [exact_layer hg.2 ⟨h.1,lt_of_le_of_ne h.2 hr⟩ hx.symm hz.symm]
  exact mul_le_mul_of_nonneg_left (hy _ (section_mem hg ha hb hl hu hx.symm hz.symm)) two_pos.le

theorem four_of_strips (hc : Strips) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω := by
  apply four_of_comparison (ts := [low,high]) (by norm_num [low,high,roof])
  intro G hg _ h
  exact two_tests hg (h low (by simp)) (h high (by simp)) (compare hc hg)

#print axioms four_of_strips

end
end VortexM2.Fourth
