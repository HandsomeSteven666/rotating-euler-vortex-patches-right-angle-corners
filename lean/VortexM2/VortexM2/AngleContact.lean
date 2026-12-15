import VortexM2.AnglePanels

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

def Lower (n m : ℕ) (d y l : ℝ) : Prop :=
  y ≠ Cell.bot m d →
    l + 4*fee n ≤ slice n m (Cell.bot m) d (Cell.bot m d) y ∧
    l + 4*fee n ≤ slice n m (Cell.top m) d (Cell.bot m d) y

def Upper (n m : ℕ) (d y l : ℝ) : Prop :=
  y ≠ Cell.top m d →
  ∀ r ∈ Icc (cutHeight (Cell.top m) y) (cutHeight (Cell.bot m) y),
    (y < Cell.top m d → r ≤ d) → (Cell.top m d < y → d ≤ r) →
    formula n m d (Cell.top m d) (height m (Cell.top m d)) r y + 4*fee n ≤ -l

def Positive (R : ℝ → ℝ → Prop) : Prop := ∃ h > 0, Panels R 0 (8/5) h

theorem Positive.certify {R : ℝ → ℝ → Prop} {f : ℝ → ℝ}
    (q : Positive R) (hi : Integrable f (heightMeasure (8/5))) (t : ℝ)
    (he : ∀ y ∈ Ioc 0 (8/5), y ≠ t → ∀ z, R y z → z ≤ f y) :
    0 < ∫ y, f y ∂heightMeasure (8/5) := by
  obtain ⟨h,hp,p⟩ := q
  rw [heightMeasure,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 8/5)]
  exact hp.trans_le (p.bound le_rfl le_rfl hi t he)

theorem low_rule (hm : 1 ≤ m) (hu : m ≤ 8) (hd : d ∈ Ioc 0 Real.pi)
    (p : Positive (Lower n m d)) (hg : G ∈ Cell.band m) : 0 < H m G d (Cell.bot m d) := by
  have hw := Cell.walls m
  have ht := Layer.bot_range m hd
  have h0 : Cell.bot m d ∈ Icc 0 (9/5) := ⟨ht.1.le,by linarith [ht.2]⟩
  have ha : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  obtain ⟨hi,he⟩ := horizontal hg.2
    (test_int m (8/5) (Cell.bot m d) (height m (Cell.bot m d)) ha)
  rw [H,real_test m hg.2.measurable (hw.cap hg) ha,he]
  apply mul_pos (by positivity)
  apply p.certify hi (Cell.bot m d)
  intro y hy hn l hl
  have hy' : y ∈ Ioc 0 (9/5) := ⟨hy.1,by linarith [hy.2]⟩
  have step {F : ℝ → ℝ} (hf : Monotone F)
      (h : l+4*fee n ≤ slice n m F d (Cell.bot m d) y) :
      l ≤ horiz F (Layer.smallTest m d) y := by
    have e := abs_le.mp (horizontal_error n m (height m (Cell.bot m d)) hf ha h0 hy' hn.symm)
    unfold Layer.smallTest
    unfold slice at h
    linarith only [h,e.1]
  have h := hl hn
  exact (le_min (step hw.Umono h.2) (step hw.Lmono h.1)).trans
    (Layer.at_bottom hm hu hg hd hy.1 hn.symm)

theorem high_rule (hd : d ∈ Ioc 0 Real.pi) (p : Positive (Upper n m d))
    (hg : G ∈ Cell.band m) (hG : G d = Cell.top m d) : H m G d (Cell.top m d) < 0 := by
  have hw := Cell.walls m
  have ht := interior_height hw hg hd
  rw [hG] at ht
  have h0 : Cell.top m d ∈ Icc 0 (9/5) := ⟨ht.1.le,by linarith [ht.2]⟩
  have ha : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  obtain ⟨hi,he⟩ := horizontal hg.2
    (test_int m (8/5) (Cell.top m d) (height m (Cell.top m d)) ha)
  rw [H,real_test m hg.2.measurable (hw.cap hg) ha,he]
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [← neg_pos,← integral_neg]
  apply p.certify hi.neg (Cell.top m d)
  intro y hy hn l hl
  have hy' : y ∈ Ioc 0 (9/5) := ⟨hy.1,by linarith [hy.2]⟩
  have hh : Cut G d (Cell.top m d) := by rw [← hG]; exact at_cut hg.2 d
  have h := hl hn (cutHeight G y) ⟨Layer.cut_anti hg.1.2 y,Layer.cut_anti hg.1.1 y⟩
    (Vertical.below hd hh) (Vertical.above hd hh)
  have e := abs_le.mp (horizontal_error n m (height m (Cell.top m d)) hg.2 ha h0 hy' hn.symm)
  simp only [Pi.neg_apply]
  linarith only [h,e.2]

#print axioms low_rule
#print axioms high_rule

end
end VortexM2.Angle
