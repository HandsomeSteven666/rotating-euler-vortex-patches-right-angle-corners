import VortexM2.SixEnvelopes

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem before_mid (hd : d ∈ Icc 0 Arch.mid) (hg : G ∈ profiles)
    (hq : G d = level) : H 6 G Real.pi roof ≤ H 6 G d level := by
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1,hd.2.trans Arch.mid_mem.2⟩
  apply compare_integral hp hg (first_int hd).1 (first_int hd).2
  intro s hs hr hx
  unfold first
  split
  next h => exact left_col hp hs hr hx h ((hg.2 h).trans_eq hq)
  next h =>
    have hd' := (lt_of_not_ge h).le
    have hz := hq.symm.trans_le (hg.2 hd')
    split
    next hm =>
      rw [across_eq]
      exact mid_col hp hs hr hx hd' hz (cos_positive ⟨hs.1.1.le,hm⟩)
    next hm =>
      rw [early_eq (cos_positive hd)]
      exact end_col hp hs hr hx hd' hz (cos_negative ⟨(lt_of_not_ge hm).le,hs.1.2⟩)

theorem after_mid (hd : d ∈ Icc Arch.mid Real.pi) (hg : G ∈ profiles)
    (hq : G d = level) : H 6 G Real.pi roof ≤ H 6 G d level := by
  have hp : d ∈ Icc 0 Real.pi := ⟨Arch.half_mem.1.trans hd.1,hd.2⟩
  apply compare_integral hp hg (last_int hp).1 (last_int hp).2
  intro s hs hr hx
  unfold last
  split
  next h => exact left_col hp hs hr hx h ((hg.2 h).trans_eq hq)
  next h =>
    have hd' := (lt_of_not_ge h).le
    have hz := hq.symm.trans_le (hg.2 hd')
    have hc := cos_negative ⟨hd.1.trans hd',hs.1.2⟩
    rw [late_eq]
    exact (end_col hp hs hr hx hd' hz hc).trans (mul_le_mul_of_nonneg_left
      (late_bound (cos_negative hd) ⟨neg_nonneg.mpr hc,(neg_unit _).2⟩
        (neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi hp.1 hs.1.2 hd'))) two_pos.le)

theorem comparison : Comparison := by
  intro G hg d hd he
  rcases le_total d Arch.mid with h|h
  · exact before_mid ⟨hd.1.le,h⟩ hg he
  exact after_mid ⟨h,hd.2⟩ hg he

theorem six : ∃ G Ω, CertifiedMfoldRightAnglePatch 6 G Ω ∧ 1/4 < Ω :=
  six_of_comparison comparison

#print axioms comparison
#print axioms six

end
end VortexM2.Six
