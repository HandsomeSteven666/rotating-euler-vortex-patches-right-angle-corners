import VortexM2.ContactArcCone

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem cut_le (hg : G ∈ Cell.band m) (hx : x ∈ Ioc 0 Real.pi) (h : y ≤ Cell.bot m x) :
    cutHeight G y ≤ x := by
  let S := insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  have h0 : 0 ∈ lowerBounds S := by
    rintro s (rfl|hs)
    · exact Real.pi_pos.le
    exact hs.1.1.le
  exact csInf_le (s := S) ⟨0,h0⟩ (mem_insert_of_mem _ ⟨hx,h.trans (hg.1.1 x)⟩)

theorem start_cut (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 endY) :
    82/100*y ≤ cutHeight G y := by
  have h1 : y ≤ 37/5000 := hy.2
  unfold cutHeight
  apply le_csInf ⟨_,mem_insert _ _⟩
  rintro s (rfl|hs)
  · linarith [Real.pi_gt_three]
  rcases le_or_gt s (1/100) with h|h
  · have hl : y ≤ Cell.top m s := hs.2.trans (hg.1.2 _)
    linarith only [hl,hy.1,top_local m ⟨hs.1.1,h⟩]
  linarith

theorem fifth_cut (hg : G ∈ Cell.band 5) (hy : y ∈ Ioc 0 endY) :
    cutHeight G y ≤ 13/10*y := by
  have h1 : y ≤ 37/5000 := hy.2
  have h : 13/10*y ∈ Ioc 0 (1/100) := ⟨by linarith [hy.1],by linarith⟩
  exact cut_le hg ⟨h.1,by linarith [Real.pi_gt_three]⟩ (by linarith only [wall_fifth h,hy.1])

theorem middle_cut (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/5)) :
    cutHeight G y ≤ 7/5*y := by
  have h : 7/5*y ∈ Ioc 0 (28/100) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact cut_le hg ⟨h.1,by linarith [Real.pi_gt_three,h.2]⟩
    (by linarith only [wall_middle m h,hy.1])

theorem half_cut (hg : G ∈ Cell.band m) (hy : y ∈ Ioc 0 (1/2)) :
    7/10*y ≤ cutHeight G y ∧ cutHeight G y ≤ 2*y := by
  have h : 2*y ∈ Ioc 0 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨?_,cut_le hg ⟨h.1,by linarith [Real.pi_gt_three,h.2]⟩
    (by linarith only [wall_half m h])⟩
  unfold cutHeight
  apply le_csInf ⟨_,mem_insert _ _⟩
  rintro s (rfl|hs)
  · linarith [Real.pi_gt_three,hy.2]
  linarith only [hy.1,hs.2.trans (((Cell.walls m).cap hg s hs.1).2.2)]

end
end VortexM2.ContactArc
