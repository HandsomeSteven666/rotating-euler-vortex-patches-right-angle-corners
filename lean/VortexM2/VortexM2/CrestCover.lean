import VortexM2.CrestCell

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

theorem cover {G : ℝ → ℝ} {cs : List ℚ} (hp : Positive m)
    (h : ∀ {i : ℕ} {y : ℝ}, i ∈ Icc 3 128 →
      |y - candidateProfile cs (node i)| ≤ 1/1000000 → Sample m i y)
    (he : ∀ s ∈ Icc 0 Real.pi, G s = candidateProfile cs s)
    (hm : MonotoneOn G (Icc 0 Real.pi))
    (hn : ∀ s ∈ Ioc 0 Real.pi, 0 ≤ F s)
    (hd : ∀ s ∈ Icc 0 Real.pi, |F s - G s| ≤ 1/1000000) :
    Covers m F := by
  intro i hi
  refine ⟨bottom_pos hp hi,?_⟩
  intro s hs
  obtain ⟨hl,hu⟩ := hi
  have ha := range_node (j:=i) ⟨by omega,by omega⟩
  have hb := range_node (j:=i+1) ⟨by omega,by omega⟩
  have ht : s ∈ Ioc 0 Real.pi := ⟨ha.1.trans_le hs.1,hs.2.trans hb.2⟩
  have h1 : Sample m i (G (node i)-1/1000000) := by
    apply h ⟨hl,hu.le⟩
    rw [he _ (Ioc_subset_Icc_self ha)]
    rw [sub_right_comm,sub_self]
    norm_num [abs_of_pos (show (0:ℝ) < 1/1000000 by norm_num)]
  have h2 : Sample m (i+1) (G (node (i+1))+1/1000000) := by
    apply h ⟨by omega,by omega⟩
    rw [he _ (Ioc_subset_Icc_self hb),add_sub_cancel_left]
    norm_num [abs_of_pos (show (0:ℝ) < 1/1000000 by norm_num)]
  refine cell h1 h2 ⟨hl,hu⟩ hs ?_ (hn _ ht)
  have hs' := Ioc_subset_Icc_self ht
  have h3 := abs_le.mp (hd s hs')
  exact ⟨by linarith only [hm (Ioc_subset_Icc_self ha) hs' hs.1,h3.1],
    by linarith only [hm hs' (Ioc_subset_Icc_self hb) hs.2,h3.2]⟩

end
end VortexM2.Crest
