import VortexM2.LensSheet
import VortexM2.LensTurn

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
include ht hg

theorem sheet_linear (hW : BoundaryLog.Lens d s Z) (hs : s ≤ 96*d)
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

theorem fibre_linear (hW : BoundaryLog.Lens d s Z) (hs : s ≤ 96*d)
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

end
end VortexM2.Lens
