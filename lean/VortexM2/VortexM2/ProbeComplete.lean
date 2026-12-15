import VortexM2.ProbeAngle

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem before_mid (hd : d ∈ Icc 0 Arch.mid) (hg : G ∈ profiles)
    (hq : G d = level) : H 7 G Real.pi roof ≤ H 7 G d level := by
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1,hd.2.trans Arch.mid_mem.2⟩
  have hc : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Arch.mid_mem.1.le).trans hd.1,hd.2⟩
  apply compare_integral hp hg (angular hd).1 (angular hd).2
  intro s hs hr hx
  have h1 (h : s ≤ Arch.mid) : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Arch.mid_mem.1.le).trans hs.1.1.le,h⟩
  have h2 {z : ℝ} (h : s ≤ Arch.mid) (hz : cost false (G s) ≤ z) :
      cols G peak s - cols G (probe d) s ≤ 2*z := by
    simpa only [one_mul,zero_mul,add_zero] using
      column hp hs hr hx (right_mem_Icc.mpr zero_le_one) (le_add_of_nonneg_right (h1 h))
        (le_refl (0:ℝ)) (neg_nonpos.mpr (mul_nonneg hc (h1 h))) hz
  unfold envelope
  split
  · rename_i h
    simpa only [mul_zero] using h2 (h.trans hd.2) (nonpos false hx)
  rename_i h
  have hj := enough (x := G s) ⟨hq.symm.trans_le (hg.2 (lt_of_not_ge h).le),hx.2⟩
  split
  · rename_i hm
    exact (h2 hm hj).trans (by norm_num)
  rename_i hm
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi Arch.mid_mem.1.le hs.1.2
    (lt_of_not_ge hm).le
  rw [Arch.mid,Real.cos_pi_div_two] at hh
  have hu : 1+Real.cos s ∈ Icc 0 1 := by
    constructor <;> linarith only [hh,Real.neg_one_le_cos s]
  exact column hp hs hr hx hu le_rfl
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc hh)) le_rfl hj

theorem comparison : Comparison := by
  intro G hg d hd he
  rcases le_total d Arch.mid with h|h
  · exact before_mid ⟨hd.1.le,h⟩ hg he
  exact (mid_compare hg).trans ((angle 7 cone hg level_pos.le).2
    Arch.half_mem ⟨hd.1.le,hd.2⟩ h)

theorem seven : ∃ G Ω, CertifiedMfoldRightAnglePatch 7 G Ω ∧ 1/4 < Ω :=
  seven_of_comparison comparison

#print axioms comparison
#print axioms seven

end
end VortexM2.Probe
