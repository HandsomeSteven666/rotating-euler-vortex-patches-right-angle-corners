import VortexM2.ReachDensity
import VortexM2.LensDensity

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

variable {Z X Y : ℂ}
open VortexM2.Lens
theorem angle (hW : Tube d s Z) (hs : s ≤ 96*d) : ‖Z‖ ≤ 192*d := by
  have hp := hW.site.phase.1
  have he := norm_sub_le_norm_sub_add_norm_sub Z (s:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he
  linarith only [he,hW.near,hs,hp]

theorem graph (hW : Tube d s Z) (hs : s ≤ 96*d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) : ‖Atlas.graph A Z‖ ≤ 288*d := by
  have he := norm_sub_le_norm_sub_add_norm_sub (Atlas.graph A Z) (F s:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hg.cap _ hW.site.phase).1] at he
  linarith only [he,hW.shift ht hg,norm_nonneg (Z-s),
    show room d s ≤ s from min_le_left _ _,hs,hW.site.phase.1,
    Atlas.graph_bound ht hg hW.site.phase]

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
include ht hg

theorem sheet_linear (hW : Tube d s Z) (hs : s ≤ 96*d)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^24)
    (ha : 1/2^300 ≤ d/2^100) (hk : k < m)
    (hx : Away (room d s) (s+x)) (he : |x| ≤ d)
    (hu : ‖U‖ ≤ 1) (h1 : ‖1-U‖ ≤ 6*d) :
    ‖sheet A m k U x (F d) Z‖ ≤ 2^23*d := by
  have hy : F d ∈ Icc 0 Real.pi := ⟨(hg.cap d hd).1,Atlas.graph_pi ht hg hd⟩
  have h0 : Away (room d s) (s+0) := by rw [add_zero];exact (phase_room hd hW.site).1
  have hz := angle hW hs
  have hf := graph hW hs ht hg
  have hb := base_motion hm.1 hl hf
  have hc := turn_near (X:=Z) (Y:=0) hm.1 hl
    (by linarith only [hz,hd.1]) (by rw [norm_zero];linarith only [hd.1]) k
  have hL := hW.arg_safe ht hg hm ha hx hy k
  have hR := hW.arg_safe ht hg hm ha h0 ⟨le_rfl,Real.pi_pos.le⟩ k
  refine contract hd.1 hl hb hc (root_norm m k) hu h1
    ((norm_sub_le _ _).trans ((add_le_add hL.2 hR.2).trans (by norm_num))) ?_
  rcases root_cases hm hk with hv|hv
  · exact Or.inl hv
  exact Or.inr (link_difference hm.1 hl hd.1 he
    (by rw [abs_of_nonneg hy.1];exact Atlas.graph_bound ht hg hd) hz hf hv)

theorem fibre_linear (hW : Tube d s Z) (hs : s ≤ 96*d)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^24)
    (ha : 1/2^300 ≤ d/2^100) (hk : k < m) :
    ‖fibre A m k d (F d) Z‖ ≤ 2^24*d := by
  have hp := hd.1
  have hc := hg.cap d hd
  have h1 := motion_le m d hc.1
  have h2 := (step_le m hp.le hc.1 hc.2.2).trans (div_le_self (by positivity)
    (by exact_mod_cast (show 1 ≤ m by have := hm.1;omega)))
  obtain ⟨_,hn,hh⟩ := phase_room hd hW.site
  rw [sub_eq_add_neg] at hn
  have hv := sheet_linear ht hg hW hs hm hd hl ha hk hh (by rw [abs_of_pos hp]) h1 h2
  have hw := sheet_linear ht hg hW hs hm hd hl ha hk hn (by rw [abs_neg,abs_of_pos hp])
    (U:=conj (mfoldPolarPoint m d (F d))) (by rwa [Complex.norm_conj])
    (by rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj])
  exact (norm_add_le _ _).trans ((add_le_add hv hw).trans_eq (by ring))

theorem normalized_bound (hW : Tube d s Z) (hs : s ≤ 96*d)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^24)
    (ha : 1/2^300 ≤ d/2^100) :
    AnalyticAt ℂ (analyticDensity A m d (F d)) Z ∧
    ‖analyticDensity A m d (F d) Z‖ ≤ 2^28/d := by
  refine ⟨(analyticDensity_bound hW ht hg hm hd ha).1,?_⟩
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  rw [analyticDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range m)
    (fun k hk => fibre_linear ht hg hW hs hm hd hl ha (Finset.mem_range.mp hk)))
      (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div,← mul_assoc,← sq]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) (by positivity : (0:ℝ) ≤ 2^24*d))
    (sq_nonneg d)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [sq_nonneg d]

end
end VortexM2.Reach
