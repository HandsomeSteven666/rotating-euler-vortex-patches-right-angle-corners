import VortexM2.ArcProfile

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

/-- Target angles whose diagonal bound is handled by integration. -/
abbrev Inner := Ioc (0:ℝ) (1/10000)

theorem phase (hd : d ∈ Inner) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith [hd.2,Real.pi_gt_three]⟩

theorem capA (s : ℝ) : centerA s ≤ Real.pi/2 := by
  rw [centerA,mul_sub,mul_one,← mul_div_assoc,sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (Real.pi-s)]

theorem box (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    0 ≤ graph c 0 s ∧ graph c 0 s ≤ 9/5 ∧
    46/100*s ≤ graph c 0 s ∧ graph c 0 s ≤ 1131/1000*s := by
  obtain ⟨hl,hu⟩ := span hc hs
  have h := Wall.qrange ⟨hs.1.le,hs.2⟩
  exact ⟨by linarith [hs.1,h.1],by linarith [capA s,Real.pi_lt_d2],
    by linarith [hs.1,h.1],by linarith [h.2]⟩

theorem target (hc : Shape c) (hd : d ∈ Inner) :
    998/1000*d ≤ graph c 0 d ∧ graph c 0 d ≤ 1131/1000*d :=
  ⟨short hc ⟨hd.1,by linarith [hd.2]⟩,(box hc (phase hd)).2.2.2⟩

theorem one_side (hc : Shape c) (hs : s ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi)
    (h : s ≤ d) : 0 ≤ graph c 0 d - graph c 0 s ∧
      graph c 0 d - graph c 0 s ≤ 1172/1000*(d-s) := by
  obtain ⟨hl,hu⟩ := increase hc hs hd h
  have ha : centerA d-centerA s ≤ d-s := by
    have he := div_le_div_of_nonneg_right (mul_self_le_mul_self hs.1 h)
      (show 0 ≤ 2*Real.pi by positivity)
    unfold centerA
    rw [mul_sub,mul_sub,mul_one,mul_one,← mul_div_assoc,← mul_div_assoc]
    linarith
  constructor
  · linarith only [hl,Wall.qmono hs hd h]
  · linarith only [hu,ha]

theorem lip (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) :
    |graph c 0 d-graph c 0 s| ≤ 1172/1000*|s-d| := by
  rcases le_total s d with h|h
  · obtain ⟨ha,hb⟩ := one_side hc ⟨hs.1.le,hs.2⟩ ⟨hd.1.le,hd.2⟩ h
    rw [abs_of_nonneg ha,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb
  obtain ⟨ha,hb⟩ := one_side hc ⟨hd.1.le,hd.2⟩ ⟨hs.1.le,hs.2⟩ h
  rw [abs_sub_comm,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr h)]
  exact hb

theorem pos (hd : d ∈ Inner) (hs : Regular d s) :
    0 < kernelN s y ∧ 0 < kernelDminus d t s y ∧ 0 < kernelDplus d t s y := by
  obtain ⟨h,h',h''⟩ := regular_cos_angles ⟨hd.1.le,(phase hd).2⟩ hs.1 hs.2.1 hs.2.2
  exact ⟨sub_pos.mpr (h.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (h'.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (h''.trans_le (Real.one_le_cosh _))⟩

theorem rate (hm : 3 ≤ m) : 2/(m:ℝ) ≤ 2/3 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (show (3:ℝ) ≤ m by exact_mod_cast hm)

theorem raw_weight (hm : 3 ≤ m) (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    weight m (graph c 0 s) ≤ 1 ∧ 1-754/1000*s ≤ weight m (graph c 0 s) := by
  obtain ⟨hy,_,_,hu⟩ := box hc hs
  unfold weight
  rw [neg_mul]
  refine ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hy)),?_⟩
  linarith only [Real.add_one_le_exp (-(2/(m:ℝ)*graph c 0 s)),
    mul_le_mul_of_nonneg_right (rate hm) hy,hu]

end
end VortexM2.Arc
