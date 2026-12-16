import VortexM2.PanelTraceBaseline

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Atlas Bridge

theorem invert192 (hc : s ∈ Ioc 0 Real.pi) (ha : u ≤ ell s) (hb : b < u)
    (hd : 192*b ≤ (u-b)*u) (he : ‖divisor Z-ell s‖ ≤ b) :
    divisor Z ≠ 0 ∧ ‖complexCenterZ Z-centerZ s‖ ≤ 1/192 := by
  have hp := zero_lt_one.trans_le (ell_low hc)
  have hr : u-b ≤ ‖divisor Z‖ := by
    have ht := norm_sub_le (divisor Z) (divisor Z-ell s)
    rw [sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at ht
    linarith only [ht,he,ha]
  have hm := sub_pos.mpr hb
  have hn := norm_pos_iff.mp (hm.trans_le hr)
  have hh : (ell s:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h0 := (norm_nonneg _).trans he
  have hf := mul_le_mul hr ha (h0.trans hb.le) (norm_nonneg _)
  refine ⟨hn,?_⟩
  change ‖(divisor Z)⁻¹ - (centerZ s:ℂ)‖ ≤ _
  rw [z_eq hc,Complex.ofReal_inv,
    show (divisor Z)⁻¹-(ell s:ℂ)⁻¹ = (ell s-divisor Z)/(divisor Z*ell s) by field_simp,
    norm_div,norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_le_iff₀ (mul_pos (hm.trans_le hr) hp)]
  linarith only [hd,hf,he]

theorem ell_four (hc : s ∈ Ioc 0 Real.pi) (hd : s ≤ 1/32) : 4 ≤ ell s := by
  have hu : centerArg s ≤ ((2:ℝ)^5)⁻¹ := by
    rw [centerArg,div_le_iff₀ Real.pi_pos]
    linarith only [(base_bounds hc).2,hd,Real.pi_gt_three]
  have hi := Real.log_le_log (arg_pos hc) hu
  rw [Real.log_inv,Real.log_pow] at hi
  push_cast at hi
  unfold ell
  linarith only [hi,Real.log_two_gt_d9]


def window (d : ℝ) := if d ≤ 1/512 then d/16 else d/200

theorem window_range (hd : d ∈ Ioc 0 Real.pi) :
    window d ≤ d/16 ∧ window d ≤ Real.pi/200 := by
  unfold window
  split <;> constructor <;> linarith [hd.1,hd.2,Real.pi_gt_three]

set_option maxHeartbeats 500000 in
theorem window_region (hs : s ∈ Ioc 0 Real.pi) (hw : ‖Z-s‖ ≤ window d)
    (hq : ‖Z-s‖ ≤ if d ≤ 1/512 then s/16 else s/200) :
    Region s Z ∧ ‖complexCenterZ Z-centerZ s‖ ≤ 1/192 := by
  have hz : ‖Z-s‖ ≤ s/16 := by split at hq <;> linarith only [hq,hs.1]
  have hf : ‖Z-s‖ ≤ s/200 ∨ d ≤ 1/512 := by split at hq <;> tauto
  by_cases hh : s ≤ 1/32
  · have he := log_close hs (r:=1/16) (by constructor <;> norm_num)
      (by rw [one_div,inv_mul_eq_div];exact hz)
    exact ⟨⟨hs,hz,Or.inl (by linarith only [hh])⟩,
      (invert192 hs (ell_four hs hh) (by norm_num) (by norm_num) he.2).2⟩
  have hu : ‖Z-s‖ ≤ s/200 := by
    rcases hf with he|he
    · exact he
    rw [window,if_pos he] at hw
    linarith only [hw,hh,he]
  have he := log_close hs (r:=1/200) (by constructor <;> norm_num)
    (by rw [one_div,inv_mul_eq_div];exact hu)
  exact ⟨⟨hs,hz,Or.inr (by linarith only [hs.1,hu])⟩,
    (invert192 hs (ell_low hs) (by norm_num) (by norm_num) he.2).2⟩

end
end VortexM2.PanelTrace
