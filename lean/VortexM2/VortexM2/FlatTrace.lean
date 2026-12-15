import VortexM2.FlatModel

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def Check (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ z ∈ chart, |z * model m P G z| ≤ 12*ε

def Trace (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop := Limit.Trace 7 m G ε ∧ Check m P G ε

theorem by_uniform {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z ∈ chart, |model m P G z| ≤ 1500*ε) : Check m P G ε := by
  intro z hz
  rw [abs_mul,abs_of_pos hz.1]
  exact (mul_le_mul hz.2 (h z hz) (abs_nonneg _) (by norm_num)).trans (by linarith only [hε])

theorem ell_upper (hd : d ∈ Ioc 0 Real.pi) : ell d ≤ endpointWeight d := by
  have hp := hd.1
  have hl : d/Real.pi ≤ centerArg d := by
    rw [centerArg,div_le_div_iff_of_pos_right Real.pi_pos]
    linarith only [(Wall.qrange (Ioc_subset_Icc_self hd)).1]
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_div hp.ne' Real.pi_pos.ne'] at hh
  rw [ell,endpointWeight,Real.log_div Real.pi_pos.ne' hp.ne']
  linarith only [hh]

theorem scaled_bound {ε : ℝ} (hε : residualCap ≤ ε) (h : Tiny d)
    (hr : Check m P G ε) (ha : |a - model m P G (centerZ d)| ≤ 3/10^12) :
    |a| ≤ ε * (4*Real.pi * endpointWeight d) := by
  have hp : 0 < ε := lt_of_lt_of_le (by norm_num [residualCap]) hε
  have he := hr _ h.zsmall
  have hl : 0 < ell d := by linarith only [h.ell_low]
  rw [abs_mul,abs_of_pos h.zsmall.1,z_eq h.angle,inv_mul_le_iff₀ hl] at he
  rw [← z_eq h.angle] at he
  have hh := (abs_sub_abs_le_abs_sub a _).trans ha
  have hw : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one
    ⟨d,h.angle.1.le,h.angle.2⟩ h.angle.1)
  rw [residualCap] at hε
  linarith only [he,hh,hε,mul_le_mul_of_nonneg_left (ell_upper h.angle) hp.le,
    mul_le_mul_of_nonneg_left h.large hp.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (mul_pos hp hw).le]

theorem trace {ε : ℝ} (hg : Frame P G Y) (hl : Lip P) (hm : m = 2 ∨ m = 3)
    (hε : residualCap ≤ ε) (ht : Trace m P G ε) : Pivot.Trace m G ε := by
  intro d hd
  rcases le_total (endpointWeight d) 128 with hv|hv
  · exact Limit.extend_trace (by decide) ht.1 hd (hv.trans (by norm_num))
  exact scaled_bound hε ⟨hd,hv⟩ ht.2 (total_error hg hl hm ⟨hd,hv⟩)

end
end VortexM2.Flat
