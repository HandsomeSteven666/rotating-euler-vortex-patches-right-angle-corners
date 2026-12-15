import VortexM2.MeshCells

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

@[simp] theorem equal (t a : ℝ) : mix t a a = a := by unfold mix;ring

theorem mix_mono (ht : t ∈ Icc 0 1) (h : a₀ ≤ b₀) (k : a₁ ≤ b₁) :
    mix t a₀ a₁ ≤ mix t b₀ b₁ :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left k ht.1)

theorem below (ht : t ∈ Icc 0 1) (h : a₀ ≤ r) (k : a₁ ≤ r) : mix t a₀ a₁ ≤ r :=
  (mix_mono ht h k).trans_eq (equal _ _)
theorem above (ht : t ∈ Icc 0 1) (h : r ≤ a₀) (k : r ≤ a₁) : r ≤ mix t a₀ a₁ :=
  (equal _ _).symm.trans_le (mix_mono ht h k)

theorem mix_mem (ht : t ∈ Icc 0 1) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    mix t a b ∈ Icc l u :=
  ⟨above ht ha.1 hb.1,below ht ha.2 hb.2⟩

theorem bary (hr : r ∈ Icc a b) : ∃ t ∈ Icc 0 1, mix t a b = r := by
  rcases (hr.1.trans hr.2).eq_or_lt with he|he
  · subst b
    exact ⟨0,⟨le_rfl,zero_le_one⟩,(equal _ _).trans (le_antisymm hr.1 hr.2)⟩
  have hp := sub_pos.mpr he
  refine ⟨(r-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hr.1) hp.le,
    (div_le_one hp).mpr (by linarith [hr.2])⟩,?_⟩
  unfold mix
  field_simp
  ring

theorem pair_mix (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (hr : r ∈ Icc (mix t a₀ a₁) (mix t b₀ b₁)) :
    ∃ r₀ ∈ Icc a₀ b₀, ∃ r₁ ∈ Icc a₁ b₁, mix t r₀ r₁ = r := by
  obtain ⟨v,hv,he⟩ := bary hr
  refine ⟨mix v a₀ b₀,mix_mem hv ⟨le_rfl,h₀⟩ ⟨h₀,le_rfl⟩,
    mix v a₁ b₁,mix_mem hv ⟨le_rfl,h₁⟩ ⟨h₁,le_rfl⟩,?_⟩
  exact Eq.trans (by unfold mix;ring) he

theorem choose_r (ht : t ∈ Icc 0 1) (ha : share a₀ a₁) (hb : share b₀ b₁)
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (hr : r ∈ Icc (mix t a₀ a₁) (mix t b₀ b₁))
    (hd : r ∈ Icc 0 Real.pi) :
    ∃ r₀ ∈ Icc a₀ b₀, ∃ r₁ ∈ Icc a₁ b₁, share r₀ r₁ ∧ mix t r₀ r₁ = r := by
  rcases hr.1.eq_or_lt with he|hl
  · exact ⟨_,⟨le_rfl,h₀⟩,_,⟨le_rfl,h₁⟩,ha,he⟩
  rcases hr.2.eq_or_lt with he|hu
  · exact ⟨_,⟨h₀,le_rfl⟩,_,⟨h₁,le_rfl⟩,hb,he.symm⟩
  obtain ⟨i,_,_,hi⟩ := locate (by decide : 0 < 48) (by simpa using hd : r ∈ Icc (node 0) (node 48))
  obtain ⟨ha₀,ha₁⟩ := (sided ha (i+1)).resolve_right
    (fun h => hl.not_le (hi.2.trans (above ht h.1 h.2)))
  obtain ⟨hb₀,hb₁⟩ := (sided hb i).resolve_left
    (fun h => hu.not_le ((below ht h.1 h.2).trans hi.1))
  have hm : mix t (max a₀ (node i)) (max a₁ (node i)) ≤ r := by
    rcases sided ha i with h|h
    · rw [max_eq_right h.1,max_eq_right h.2,equal]
      exact hi.1
    rw [max_eq_left h.1,max_eq_left h.2]
    exact hr.1
  have hn : r ≤ mix t (min b₀ (node (i+1))) (min b₁ (node (i+1))) := by
    rcases sided hb (i+1) with h|h
    · rw [min_eq_left h.1,min_eq_left h.2]
      exact hr.2
    rw [min_eq_right h.1,min_eq_right h.2,equal]
    exact hi.2
  have hi' := order (show i ≤ i+1 by omega)
  obtain ⟨x,hx,z,hz,h⟩ := pair_mix
    (max_le (le_min h₀ ha₀) (le_min hb₀ hi')) (max_le (le_min h₁ ha₁) (le_min hb₁ hi')) ⟨hm,hn⟩
  simp only [mem_Icc,max_le_iff,le_min_iff] at hx hz
  exact ⟨x,⟨hx.1.1,hx.2.1⟩,z,⟨hz.1.1,hz.2.1⟩,⟨i,⟨hx.1.2,hx.2.2⟩,⟨hz.1.2,hz.2.2⟩⟩,h⟩

end
end VortexM2.Mesh
