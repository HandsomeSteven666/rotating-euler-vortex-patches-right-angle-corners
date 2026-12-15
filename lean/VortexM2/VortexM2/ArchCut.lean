import VortexM2.ArchTail

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem parts {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 roof) (hx : x ∈ Icc 0 roof) :
    IntervalIntegrable f volume 0 x ∧ IntervalIntegrable f volume x roof := by
  constructor
  · apply hi.mono_set
    rw [uIcc_of_le hx.1,uIcc_of_le r_pos.le]
    exact Icc_subset_Icc_right hx.2
  apply hi.mono_set
  rw [uIcc_of_le hx.2,uIcc_of_le r_pos.le]
  exact Icc_subset_Icc_left hx.1

theorem to_end {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 roof)
    (h : ∀ y ∈ Ioo x roof, 0 ≤ f y) (hx : x ∈ Icc 0 roof) :
    (∫ y in (0:ℝ)..x, f y) ≤ ∫ y in (0:ℝ)..roof, f y := by
  obtain ⟨i,j⟩ := parts hi hx
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hx.2
    (continuous_const (y := (0:ℝ)) |>.intervalIntegrable _ _) j h
  rw [intervalIntegral.integral_zero] at hu
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  exact le_add_of_nonneg_right hu

theorem base_le (hx : x ∈ Icc 0 roof) : (∫ y in (0:ℝ)..x, baseline y) ≤ 4/5 := by
  rcases le_or_gt x edge with h|h
  · exact (initial ⟨hx.1,h⟩).1.trans (by norm_num)
  refine (to_end Arch.total.1 ?_ hx).trans Arch.total.2
  intro y hy
  exact mul_nonneg (Vertical.wpos 8 y).le
    (zero_le_one.trans (top_range ⟨h.trans hy.1,hy.2⟩).1)

theorem deduct {f : ℝ → ℝ} (hp : ∀ {x : ℝ}, x ∈ Icc 0 1 → 0 ≤ f x)
    (hu : ∀ {y : ℝ}, y ∈ Ioo edge roof → f (Real.exp (-y)) ≤ 1)
    (hi : IntervalIntegrable (discounted f) volume 0 roof ∧
      4/5 < ∫ y in (0:ℝ)..roof, discounted f y) (hx : x ∈ Icc 0 roof) :
    (∫ y in (0:ℝ)..x, baseline y) ≤ ∫ y in (0:ℝ)..x, discounted f y := by
  rcases le_or_gt x edge with h|h
  · apply (initial ⟨hx.1,h⟩).1.trans
    apply intervalIntegral.integral_nonneg hx.1
    intro y hy
    exact mul_nonneg (Vertical.wpos _ _).le
      (hp ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1)⟩)
  have hf : IntervalIntegrable (fun y => baseline y-discounted f y) volume 0 roof :=
    Arch.total.1.sub hi.1
  have hj := to_end hf (by
    intro y hy
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      ((hu ⟨h.trans hy.1,hy.2⟩).trans (top_range ⟨h.trans hy.1,hy.2⟩).1)
      (Vertical.wpos 8 y).le)) hx
  rw [intervalIntegral.integral_sub (base_int hx) (parts hi.1 hx).1,
    intervalIntegral.integral_sub Arch.total.1 hi.1] at hj
  linarith only [hj,Arch.total.2,hi.2]

def mix (t a b : ℝ) := (1-t)*a+t*b

theorem mix_le (ht : t ∈ Icc 0 1) (ha : a ≤ x) (hb : b ≤ z) :
    mix t a b ≤ mix t x z :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

def claim (t y : ℝ) := baseline y - mix t (discounted ded0 y) (discounted ded1 y)

theorem claim_cut (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 roof) :
    IntervalIntegrable (claim t) volume 0 x ∧ (∫ y in (0:ℝ)..x, claim t y) ≤ 0 := by
  have ha := deduct positive0 (fun hy => (top_ded hy).1) debit0 hx
  have hb := deduct positive1 (fun hy => (top_ded hy).2) debit1 hx
  have i := ((parts debit0.1 hx).1.const_mul (1-t))
  have j := ((parts debit1.1 hx).1.const_mul t)
  refine ⟨(base_int hx).sub (i.add j),?_⟩
  unfold claim mix
  rw [intervalIntegral.integral_sub (base_int hx) (i.add j),
    intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h := mix_le ht ha hb
  unfold mix at h
  linarith only [h]

#print axioms claim_cut

end
end VortexM2.Arch
