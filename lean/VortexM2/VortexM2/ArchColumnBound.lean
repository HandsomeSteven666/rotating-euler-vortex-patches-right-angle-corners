import VortexM2.ArchReturn

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

def bill (u x : ℝ) :=
  (∫ y in (0:ℝ)..x, baseline y) - u*(∫ y in (0:ℝ)..x, credit y)

theorem unit_bill (hx : x ∈ Icc 0 roof) :
    bill 1 x ≤ 0 ∧ (1 ≤ x → bill 1 x ≤ 4/5-9/4) := by
  rw [bill,one_mul]
  rcases le_or_gt x edge with h|h
  · have hj := initial ⟨hx.1,h⟩
    have hp : 0 ≤ ∫ y in (0:ℝ)..x, credit y := by
      apply intervalIntegral.integral_nonneg hx.1
      exact fun y hy => pos_credit ⟨hy.1,hy.2.trans hx.2⟩
    refine ⟨sub_nonpos.mpr (hj.1.trans hp),?_⟩
    intro hh
    have he : (1:ℝ) ∈ Icc 0 edge := by norm_num [edge]
    obtain ⟨i,hu⟩ := before_edge he
    have j : IntervalIntegrable credit volume 1 x := by
      apply full_credit.1.mono_set
      rw [uIcc_of_le hh,uIcc_of_le r_pos.le]
      exact Icc_subset_Icc zero_le_one hx.2
    have hl : 0 ≤ ∫ y in (1:ℝ)..x, credit y := by
      apply intervalIntegral.integral_nonneg hh
      exact fun y hy => pos_credit ⟨zero_le_one.trans hy.1,hy.2.trans hx.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i j]
    linarith only [hj.2 hh,early,hu,hl]
  have hi : IntervalIntegrable (fun y => baseline y-credit y) volume 0 roof :=
    Arch.total.1.sub full_credit.1
  have he := to_end hi (fun _ hy => sub_nonneg.mpr (after_edge ⟨h.trans hy.1,hy.2⟩).2) hx
  rw [intervalIntegral.integral_sub (base_int hx) (parts full_credit.1 hx).1,
    intervalIntegral.integral_sub Arch.total.1 full_credit.1] at he
  constructor
  · linarith only [he,Arch.total.2,full_credit.2]
  intro _
  linarith only [he,Arch.total.2,full_credit.2]

theorem large_bill (hx : x ∈ Icc 1 roof) (hu : u ∈ Icc 0 1) :
    bill u x ≤ 4/5-u*(9/4) := by
  have h : x ∈ Icc 0 roof := ⟨zero_le_one.trans hx.1,hx.2⟩
  have he := mix_le hu (base_le h) ((unit_bill h).2 hx.1)
  unfold mix bill at *
  linarith only [he]

theorem allowance (hu : u ∈ Icc 0 1) (hs : u ≤ 1+Real.cos s) (hy : y ∈ Ioo 0 roof) :
    u*credit y ≤ weight 8 y*(Real.log (kernelN Real.pi y)-Real.log (kernelN s y)+
      factor*(kernelU s y-kernelU Real.pi y) +
      (Real.log (Real.cosh (roof-y)+Real.cos s)-Real.log (kernelN 0 (roof-y)))) := by
  have ha := surface_le hy.1 hu.1 hs
  have hb := cutback_le (sub_pos.mpr hy.2) hu hs
  have hw := (Vertical.wpos 8 y).le
  rcases le_or_gt y edge with h|h
  · have hc : credit y ≤ weight 8 y*surface y := by
      rw [credit,if_pos h]
      exact max_le (mul_nonneg hw (surf_pos hy.1.le))
        (mul_le_mul_of_nonneg_left (surface_bound hy.1.le) hw)
    apply le_trans (mul_le_mul_of_nonneg_left hc hu.1)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (ha.trans (le_add_of_nonneg_right (sub_nonneg.mpr (cap_one s hy.2)))) hw
  have hc := (after_edge ⟨h,hy.2⟩).1
  apply le_trans (mul_le_mul_of_nonneg_left hc hu.1)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (le_add_of_nonneg_left ((mul_nonneg hu.1 (surf_pos hy.1.le)).trans ha))) hw

theorem peak_le (hu : u ∈ Icc 0 1) (hs : u ≤ 1+Real.cos s) (hy : y ∈ Ioo 0 roof) :
    peak (s,y) ≤ 2*(baseline y - u*credit y) := by
  have h := allowance hu hs hy
  unfold peak source Source.test W V baseline Barrier.P
  dsimp only
  rw [Band.top_eq,Barrier.B]
  unfold factor at h
  unfold kernelN at h ⊢
  linarith only [h]

theorem column (hu : u ∈ Icc 0 1) (hs : u ≤ 1+Real.cos s) (hr : Regular Real.pi s)
    (hg : G s ∈ Icc 0 roof) : cols G peak s ≤ 2*bill u (G s) := by
  have i := base_int hg
  have j := (parts full_credit.1 hg).1.const_mul u
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hg.1 (col_int full_mem hr roof (G s))
    ((i.sub j).const_mul 2) (fun _ hy => peak_le hu hs ⟨hy.1,hy.2.trans_le hg.2⟩)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i j,
    intervalIntegral.integral_const_mul] at h
  exact h

end
end VortexM2.Arch
