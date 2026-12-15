import VortexM2.ArchColumnBound

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

def charge (s : ℝ) := 2*(4/5-(1+Real.cos s)*(9/4))
def ceiling (s : ℝ) := if s ≤ mid then 0 else charge s

theorem ceiling_int :
    Integrable ceiling phaseMeasure ∧
    (∫ s, ceiling s ∂phaseMeasure) = 9/2 - 29/20*Real.pi := by
  have h0 : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 mid := continuous_const.intervalIntegrable _ _
  have hc : Continuous charge := by unfold charge; fun_prop
  have h₁ := hc.intervalIntegrable (μ := volume) mid Real.pi
  obtain ⟨i,h⟩ := Sharp.replace mid_mem.1.le h0 (g := ceiling) (fun _ hx => if_pos hx.2)
  obtain ⟨j,k⟩ := Sharp.replace mid_mem.2 h₁ (g := ceiling) (fun _ hx => if_neg hx.1.not_le)
  have hd (x : ℝ) : HasDerivAt (fun s => 2*(4/5*s-(s+Real.sin s)*(9/4))) (charge x) x := by
    convert ((((hasDerivAt_id' x).const_mul (4/5)).sub
      (((hasDerivAt_id' x).add (Real.hasDerivAt_sin x)).mul_const (9/4))).const_mul 2) using 1
    rw [charge,mul_one]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp (i.trans j),?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals i j,h,k,intervalIntegral.integral_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h₁,mid,
    Real.sin_pi,Real.sin_pi_div_two]
  ring

theorem cap_col (hg : G ∈ strip lo (hi roof)) (ht : 1 ≤ G mid) (hs : Regular Real.pi s) :
    cols G peak s ≤ ceiling s := by
  obtain ⟨ha,hb,_⟩ := (cone (by norm_num [roof] : roof ∈ Icc 1 6)).cap hg s hs.1
  unfold ceiling
  split
  · rename_i he
    have hp := Real.cos_nonneg_of_mem_Icc (show s ∈ Icc (-(Real.pi/2)) (Real.pi/2)
      from ⟨by linarith [Real.pi_pos,hs.1.1],he⟩)
    exact (column (right_mem_Icc.mpr zero_le_one) (le_add_of_nonneg_right hp) hs ⟨ha,hb⟩).trans
      (mul_nonpos_of_nonneg_of_nonpos two_pos.le (unit_bill ⟨ha,hb⟩).1)
  rename_i he
  have hh : mid < s := lt_of_not_ge he
  have hu : 1+Real.cos s ∈ Icc 0 1 := by
    have hp := Real.cos_le_cos_of_nonneg_of_le_pi mid_mem.1.le hs.1.2 hh.le
    rw [mid,Real.cos_pi_div_two] at hp
    constructor <;> linarith [Real.neg_one_le_cos s]
  apply (column hu le_rfl hs ⟨ha,hb⟩).trans
  exact mul_le_mul_of_nonneg_left (large_bill ⟨ht.trans (hg.2 hh.le),hb⟩ hu) two_pos.le

theorem high_case (hg : G ∈ strip lo (hi roof)) (ht : 1 ≤ G mid) :
    H 8 G Real.pi roof < 0 := by
  obtain ⟨i,h⟩ := view full_mem hg roof
  have hh := integral_mono_ae i ceiling_int.1 ((regular_ae Real.pi).mono
    (fun _ hs => cap_col hg ht hs))
  rw [ceiling_int.2] at hh
  rw [h]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith [Real.pi_gt_d2])

theorem checked : Test 8 roof := by
  intro G hg h
  rcases le_total (G mid) 1 with ht|ht
  · have hp := (interior_height (cone (by norm_num [roof] : roof ∈ Icc 1 6)) hg mid_mem).1
    exact (low_case hg ⟨hp,ht⟩).trans_eq (h ht)
  exact (high_case hg ht).le

theorem eight : ∃ G Ω, CertifiedMfoldRightAnglePatch 8 G Ω ∧ 1/4 < Ω :=
  eight_of_test checked

#print axioms high_case
#print axioms checked
#print axioms eight

end
end VortexM2.Arch
