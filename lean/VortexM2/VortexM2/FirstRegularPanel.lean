import VortexM2.ArchiveForcingFormula
import Mathlib.Data.Real.Pi.Bounds

open Set
namespace VortexM2

theorem firstObservation_d_range {L : ℝ} (hL : L∈Icc (1:ℝ) (6/5)) :
    Real.pi*Real.exp (1-L)∈Icc (5/2:ℝ) Real.pi := by
  have he := Real.add_one_le_exp (1-L)
  have hlow : (4/5:ℝ) ≤ Real.exp (1-L) := by linarith [hL.2]
  have hup : Real.exp (1-L) ≤ 1 := by
    calc
      Real.exp (1-L) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [hL.1])
      _ = 1 := Real.exp_zero
  constructor
  · calc
      (5/2:ℝ) ≤ (3.14:ℝ)*(4/5) := by norm_num
      _ ≤ Real.pi*Real.exp (1-L) :=
        mul_le_mul Real.pi_gt_d2.le hlow (by norm_num) Real.pi_pos.le
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hup Real.pi_pos.le

theorem firstTrace_regular_panel_geometry {L s : ℝ}
    (hL : L∈Icc (1:ℝ) (6/5)) (hs : s∈Icc (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    d*(1/10^21)<1 ∧ 2<d-d/32 ∧ |s-d|≤Real.pi ∧ |s|≤Real.pi ∧ (1/2:ℝ)≤|s-d| := by
  intro d
  have hd := firstObservation_d_range hL
  rcases hd with ⟨hd₁,hd₂⟩
  change (5/2:ℝ)≤d at hd₁
  change d≤Real.pi at hd₂
  refine ⟨?_,by linarith,?_,?_,?_⟩
  · norm_num
    nlinarith [hd₂,Real.pi_lt_d2]
  · exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  · exact abs_le.mpr ⟨by linarith [hs.1,Real.pi_gt_d2],by linarith [hs.2,Real.pi_gt_d2]⟩
  · rw [abs_of_neg (by linarith [hs.2] : s-d<0)]
    linarith [hs.2]

theorem firstTrace_regular_panel_log_lower {L s g t : ℝ}
    (hL : L∈Icc (1:ℝ) (6/5)) (hs : s∈Icc (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    (1/5:ℝ) ≤ kernelN s g ∧ (1/20:ℝ) ≤ kernelDminus d t s g := by
  intro d
  have hh := firstTrace_regular_panel_geometry hL hs
  change d*(1/10^21)<1 ∧ 2<d-d/32 ∧ |s-d|≤Real.pi ∧ |s|≤Real.pi ∧ (1/2:ℝ)≤|s-d| at hh
  have hk : (1/5:ℝ) ≤ 2/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2,Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]
  have hs2 : (1:ℝ)≤s^2 := by nlinarith [hs.1, mul_nonneg (by linarith [hs.1] : 0≤s+1) (sub_nonneg.mpr hs.1)]
  have hd2 : (1/4:ℝ)≤(s-d)^2 := by
    have h := hh.2.2.2.2
    have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) h
    nlinarith [sq_abs (s-d)]
  constructor
  · calc
      (1/5:ℝ) = (1/5)*1 := by ring
      _ ≤ (2/Real.pi^2)*s^2 := mul_le_mul hk hs2 (by norm_num) (by positivity)
      _ ≤ _ := kernelN_angular_minorant hh.2.2.2.1
  · calc
      (1/20:ℝ) = (1/5)*(1/4) := by ring
      _ ≤ (2/Real.pi^2)*(s-d)^2 := mul_le_mul hk hd2 (by norm_num) (by positivity)
      _ ≤ _ := kernelN_angular_minorant hh.2.2.1

#print axioms firstTrace_regular_panel_geometry
#print axioms firstTrace_regular_panel_log_lower
end VortexM2
