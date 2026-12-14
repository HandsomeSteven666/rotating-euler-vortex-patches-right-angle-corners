import VortexM2.Center34Rows
import VortexM2.LocalizedPhaseBump
import VortexM2.CertifiedWoodbury

open Set MeasureTheory Filter Topology
namespace VortexM2.Low
open Sector FiniteCert
noncomputable section
variable {m : ℕ} {G : ℝ → ℝ} {x : E} {c : List ℚ}

theorem direction (v : E) : Direction (sourceDirection v) ‖v‖ :=
  ⟨(extendedPerturbation_continuous (weightedBanachEquiv v)).measurable,norm_nonneg _,
   fun _ hs => extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le⟩

def density (m : ℕ) (G : ℝ → ℝ) (d s : ℝ) :=
  weight m (G s)*K m d (G d) s (G s)

theorem densInt (hm : 2 ≤ m) (g : Profile G) (h : Tight G)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) (v : E) :
    Integrable (fun s => sourceDirection v s * density m G d s) Sector.μ :=
  source_int (by omega) d.2 (g.pos d hd d.2.2).le g.cont.measurable (cap g h)
    (direction v).meas (direction v).pos (direction v).bd

theorem densDom (hm : 2 ≤ m) (g : Profile G) (h : Tight G)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) (v : E) :
    ∀ᵐ s ∂Sector.μ, ‖sourceDirection v s * density m G d s‖ ≤
      ‖v‖ * rowBound m d |G d| (2*Real.pi) s := by
  filter_upwards [regular_ae d] with s hs
  exact source_le (by omega) d.2 (g.pos d hd d.2.2).le le_rfl (norm_nonneg _) hs
    (cap g h s hs.1).1 (cap g h s hs.1).2.1 ((direction v).bd s hs.1)

def pointOp (hm : 2 ≤ m) (g : Profile G) (h : Tight G) (d : PhaseInterval) :
    E →L[ℝ] ℝ := by
  let B := rowBound m d |G d| (2*Real.pi)
  let a := (1/(4*Real.pi))/den d
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun v => row m G (sourceDirection v) d
      map_add' := fun v w => by
        by_cases hz : (d:ℝ) = 0
        · simp [hz,row,den]
        have hp := lt_of_le_of_ne d.2.1 (Ne.symm hz)
        have he (s : ℝ) : sourceDirection (v+w) s = sourceDirection v s + sourceDirection w s :=
          mul_add _ _ _
        unfold row source
        simp only [he,add_mul]
        have hh := integral_add (densInt hm g h d hp v) (densInt hm g h d hp w)
        unfold density at hh
        rw [hh,mul_add,add_div]
      map_smul' := fun r v => by
        have he (s : ℝ) : sourceDirection (r • v) s = r * sourceDirection v s := mul_left_comm s r _
        simp only [row,source,he,mul_assoc r, RingHom.id_apply,smul_eq_mul]
        rw [integral_const_mul]
        ring }
  apply L.mkContinuous (‖a‖ * (∫ s, B s ∂Sector.μ))
  intro v
  change ‖1/(4*Real.pi) * (∫ s, sourceDirection v s * density m G d s ∂Sector.μ) / den d‖ ≤ _
  by_cases hz : (d:ℝ) = 0
  · simp [a,den,hz]
  rw [mul_div_right_comm,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp := lt_of_le_of_ne d.2.1 (Ne.symm hz)
  refine (norm_integral_le_of_norm_le ((row_integrable m d |G d| (2*Real.pi)).const_mul ‖v‖)
    (densDom hm g h d hp v)).trans_eq ?_
  rw [integral_const_mul,mul_comm]

def sourceOp (hm : 2 ≤ m) (g : Profile G) (h : Tight G) : Op := by
  let P := pointOp hm g h
  let V : E → C(PhaseInterval,ℝ) := fun v =>
    ⟨fun d => P d v,(row_cont hm g h (direction v)).restrict⟩
  have hpoint (v : E) : ∃ C, ∀ d : PhaseInterval, ‖P d v‖ ≤ C :=
    ⟨‖V v‖,fun d => ContinuousMap.norm_coe_le_norm (V v) d⟩
  let B := Classical.choose (banach_steinhaus hpoint)
  have hb : ∀ d : PhaseInterval, ‖P d‖ ≤ B := Classical.choose_spec (banach_steinhaus hpoint)
  let L : E →ₗ[ℝ] E :=
    { toFun := fun v => ⟨V v,show row m G (sourceDirection v) 0 = 0 by simp [row,den]⟩
      map_add' := fun v w => by
        apply Subtype.ext
        ext d
        exact map_add (P d) v w
      map_smul' := fun r v => by
        apply Subtype.ext
        ext d
        exact map_smul (P d) r v }
  apply L.mkContinuous (max 0 B)
  intro v
  change ‖V v‖ ≤ _
  apply (ContinuousMap.norm_le _ (mul_nonneg (le_max_left _ _) (norm_nonneg _))).mpr
  intro d
  exact ((P d).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hb d).trans (le_max_right _ _)) (norm_nonneg _))

theorem source_eval (hm : 2 ≤ m) (g : Profile G) (h : Tight G) (v : E) (d : PhaseInterval) :
    (sourceOp hm g h v).1 d = row m G (sourceDirection v) d := rfl

theorem vanishing (hm : 2 ≤ m) (g : Profile G) (h : Tight G)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) (hz : d ≠ zeroPhase) :
    Tendsto (fun n => row m G (sourceDirection (phaseBumpSeq d hz n)) d) atTop (𝓝 0) := by
  let v (n : ℕ) := phaseBumpSeq d hz n
  have hi := row_integrable m d |G d| (2*Real.pi)
  have hdom (n : ℕ) : ∀ᵐ s ∂Sector.μ, ‖sourceDirection (v n) s * density m G d s‖ ≤
      rowBound m d |G d| (2*Real.pi) s := by
    simpa only [v,phaseBumpSeq_norm,one_mul] using densDom hm g h d hd (v n)
  have he : ∀ᵐ s ∂Sector.μ, Tendsto (fun n => sourceDirection (v n) s * density m G d s)
      atTop (𝓝 0) := by
    filter_upwards [regular_ae d] with s hs
    have hsc : clampPhase s ≠ d := by
      rw [show clampPhase s = (⟨s,hs.1.1.le,hs.1.2⟩ : PhaseInterval) from
        clampPhase_at_interval ⟨s,hs.1.1.le,hs.1.2⟩]
      exact fun h => hs.2.1 (congrArg Subtype.val h)
    apply tendsto_const_nhds.congr'
    filter_upwards [phaseBumpSeq_eventually_zero d (clampPhase s) hz hsc] with n hn
    change 0 = s * (phaseBumpSeq d hz n).1 (clampPhase s) * density m G d s
    rw [hn,mul_zero,zero_mul]
  have ht := tendsto_integral_of_dominated_convergence (μ := Sector.μ)
    (f := fun _ => (0:ℝ)) _ (fun n => (densInt hm g h d hd (v n)).aestronglyMeasurable) hi hdom he
  simpa only [row,source,density,v,integral_zero,mul_zero,zero_div] using
    (ht.const_mul (1/(4*Real.pi))).div_const (den d)

#print axioms source_eval
#print axioms vanishing
end
end VortexM2.Low
