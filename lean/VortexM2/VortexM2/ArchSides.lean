import VortexM2.ArchWedge

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

abbrev lo := Barrier.lower small
abbrev hi (M : ℝ) := Barrier.upper big M
abbrev slope := big*(2*Real.pi)

theorem cone (hM : M ∈ Icc 1 6) : Cone lo (hi M) M slope := by
  have hs : small ≤ big := ss.trans (by norm_num [big])
  have hhM : small*Real.pi^2 ≤ M :=
    (mul_le_mul_of_nonneg_right ss (sq_nonneg _)).trans
      (le_trans (by nlinarith [pi4,Real.pi_pos] : 1/40*Real.pi^2 ≤ 1) hM.1)
  exact Barrier.cone sp hs hhM

theorem sides (hm : 1 ≤ m) (hM : M ∈ Icc 1 6) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hg : G ∈ strip lo (hi M))
    (hd : d ∈ Ioc 0 Real.pi) :
    (G d = lo d → 0 < H m G d (G d)) ∧
    (G d = hi M d → G d < M → H m G d (G d) < 0) := by
  have w := cone hM
  have hf (G : ℝ → ℝ) (hg : G ∈ strip (Barrier.lower small) (Barrier.upper big M)) :=
    flux_bounds (by omega : 1 ≤ m) (Monotone.measurable hg.2)
      (fun _ h h' => (interior_height w hg ⟨h,h'⟩).1)
      (fun s h => (w.cap hg s h).2.1)
  constructor
  · intro h
    rw [lo,Barrier.eval _ ⟨hd.1.le,hd.2⟩] at h
    rw [h]
    have hc : Cap G M Wedge.K := by
      intro s hx
      obtain ⟨hl,hu,hk⟩ := w.cap hg s hx
      have hK : big*(2*Real.pi) ≤ Wedge.K := by unfold big Wedge.K; linarith [pi4]
      exact ⟨hl,hu,hk.trans (mul_le_mul_of_nonneg_right hK hx.1.le)⟩
    have h' : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hd.1).le,by linarith [hd.2,hd.1]⟩
    have hh : small*Barrier.curve d/2 ≤ G (d/2) := by
      refine le_trans ?_ (hg.1.1 _)
      rw [lo,Barrier.eval _ h',mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ sp.le
      unfold Barrier.curve
      nlinarith [sq_nonneg d]
    exact low hm hbM hd rfl hg.2 hc hh h (hf G hg).1.le
  intro he hb
  rw [hi,Barrier.upper,Barrier.eval _ ⟨hd.1.le,hd.2⟩] at he
  have h : G d = big*Barrier.curve d := by
    rcases le_total M (big*Barrier.curve d) with ht|ht
    · rw [min_eq_right ht] at he
      exact (hb.ne he).elim
    rwa [min_eq_left ht] at he
  rw [h] at hb ⊢
  have hu : 1000000*d ≤ big*Barrier.curve d := by
    unfold big
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (Barrier.base ⟨hd.1.le,hd.2⟩).1
    nlinarith [Real.pi_gt_three,hd.1]
  exact high hm hM.2 hbM hd hu ⟨by linarith [hd.1],hb.le⟩ hg.2 (w.cap hg) h (hf G hg).2

#print axioms sides

end
end VortexM2.Arch
