import VortexM2.FiveAverage

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem comparison_of_split (h : Split) : Comparison level := by
  intro G hg d hd hq hz
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  apply le_trans _ hz.le
  obtain ⟨hi,he⟩ := cut_int hd hg hq h
  apply compare_integral hp hg hi he
  intro s hs hr hx
  rw [vert_eq hp hs hr]
  rcases le_or_gt s d with ht|ht
  · rw [indicator_of_not_mem (show s ∉ Ioc d Real.pi from fun h => h.1.not_le ht)]
    exact pre_col hp hs hr ht ⟨hx.1,(hg.2 ht).trans_eq hq⟩
  rw [indicator_of_mem (show s ∈ Ioc d Real.pi from ⟨ht,hs.1.2⟩),secant,
    le_div_iff₀ shift_pos,mul_comm _ shift]
  exact chord hp hs hr ⟨hq.symm.trans_le (hg.2 ht.le),hx.2⟩

theorem five_of_split (h : Split) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 5 G Ω ∧ 1/4 < Ω :=
  five_of_top (top_of_comparison inside (comparison_of_split h))

#print axioms mixing
#print axioms split_of_angular
#print axioms comparison_of_split
#print axioms five_of_split

end
end VortexM2.Five
