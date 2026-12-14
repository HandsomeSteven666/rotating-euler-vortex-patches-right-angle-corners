import VortexM2.Center34Trace

/-! Reweight a unit-exponent source row. For the diagonal use the displacement
exp((1 - 2/m)G) - 1, which is O(s). This avoids a new singular limit proof. -/
open Set MeasureTheory
namespace VortexM2.Low
open Sector
noncomputable section
variable {m : ℕ} {G v : ℝ → ℝ} {L : ℝ}

def aux (G v : ℝ → ℝ) (d : ℝ) :=
  ∫ s, v s * (Real.exp (-G s)*kernelCorrected d (G d) s (G s)) ∂Sector.μ
def mass (G v : ℝ → ℝ) :=
  ∫ s, v s * (Real.exp (-G s)*kernelU s (G s)) ∂Sector.μ

structure Direction (v : ℝ → ℝ) (L : ℝ) : Prop where
  meas : Measurable v
  pos : 0 ≤ L
  bd : ∀ s ∈ Ioc 0 Real.pi, |v s| ≤ L*s

theorem Direction.cont (g : Profile G) (h : Tight G) (hv : Direction v L) :
    ContinuousOn (continuousSourceRow G v) (Icc 0 Real.pi) :=
  continuousSourceRow_continuousOn g.cont.measurable hv.meas hv.pos g.cont.continuousOn
    (fun s hs => (cap g h s hs).1) (fun s hs => (cap g h s hs).2.1)
    (fun s hs => (cap g h s hs).2.2) hv.bd (ratio g)

theorem Direction.integral (g : Profile G) (h : Tight G) (hv : Direction v L)
    {d : ℝ} (hd : d ∈ Ioc 0 Real.pi) (r : ℝ) :
    Integrable (fun s => v s * (Real.exp (-G s)*kernelCorrected d (G d) s (G s)) +
      r * (v s * (Real.exp (-G s)*kernelU s (G s)))) Sector.μ ∧
    (∫ s, v s * (Real.exp (-G s)*kernelCorrected d (G d) s (G s)) +
      r * (v s * (Real.exp (-G s)*kernelU s (G s))) ∂Sector.μ) =
        aux G v d + r * mass G v := by
  have ha := (source_tangent_intervalIntegrable g.cont.measurable hv.meas ⟨hd.1.le,hd.2⟩
    (g.pos d hd.1 hd.2).le hv.pos (fun s hs => (cap g h s hs).1)
    (fun s hs => (cap g h s hs).2.1) (fun s hs => (cap g h s hs).2.2) hv.bd).1
  have hb := (weighted_source_U_integrable g.cont.measurable hv.meas hv.pos
    (fun s hs => (cap g h s hs).1) (fun s hs => (cap g h s hs).2.2) hv.bd).1.const_mul r
  exact ⟨ha.add hb,(integral_add ha hb).trans (by rw [integral_const_mul]; rfl)⟩

theorem row_cont (hm : 2 ≤ m) (g : Profile G) (h : Tight G) (hv : Direction v L) :
    ContinuousOn (row m G v) (Icc 0 Real.pi) := by
  let w (s : ℝ) := phaseWeight m G s * v s
  have hw : Direction w (Real.exp (2*Real.pi)*L) := by
    refine ⟨(phase_cont m g).measurable.mul hv.meas,mul_nonneg (Real.exp_pos _).le hv.pos,?_⟩
    intro s hs
    unfold w
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (phase_bounds hm g h s hs).1 (hv.bd s hs) (abs_nonneg _) (Real.exp_pos _).le
  let f (d : ℝ) := correctionH (G d) - height m (G d)
  have hf : Continuous f := by unfold f correctionH height weight; have := g.cont; fun_prop
  have hf' : ContinuousOn (fun d => f d / den d) (Icc 0 Real.pi) := by
    apply lift_cont (n := 2) (A := 4) (by norm_num) hf
    intro d hd
    have hg := (g.pos d hd.1 hd.2).le
    have h1 := height_gap hm hg
    have h2 := height_minus_correction_le_quad hg
    have h3 := correctionH_le_height (G d)
    have h4 := pow_le_pow_left₀ hg (h d hd) 2
    unfold f
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,sq_nonneg d]
  apply ((hw.cont g h).add (hf'.mul (continuousOn_const (c := massU G w)))).congr
  intro d hd
  rcases hd.1.eq_or_lt with hz|hp
  · subst d
    simp [row,den,continuousSourceRow]
  have hd' : d ∈ Ioc 0 Real.pi := ⟨hp,hd.2⟩
  have he : source m G v d (G d) = 1/(4*Real.pi) * (aux G w d + 2*f d * mass G w) := by
    unfold source
    rw [← (hw.integral g h hd' (2*f d)).2]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ (fun s => ?_)
    dsimp only [f,w,K,kernelCorrected]
    rw [← phase_cancel m G s]
    ring
  dsimp only [row]
  rw [he,continuousSourceRow,if_neg hp.ne',sourceDerivativeRow,intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold den massU aux mass Sector.μ
  ring

theorem diag_cont (hm : 2 ≤ m) (g : Profile G) (h : Tight G) :
    ContinuousOn (diag m G) (Icc 0 Real.pi) := by
  let v (s : ℝ) := phaseWeight m G s - 1
  have hv : Direction v (2*Real.exp (2*Real.pi)) :=
    ⟨(phase_cont m g).measurable.sub measurable_const,by positivity,
      fun s hs => (phase_bounds hm g h s hs).2⟩
  have h0 := continuousNormalizedMultiplier_continuousOn g.cont.measurable g.cont.continuousOn
    (fun s hs => (cap g h s hs).1) (fun s hs => (cap g h s hs).2.1)
    (fun s hs => (cap g h s hs).2.2) (ratio g)
  have hf : ContinuousOn (fun d => correctionH (G d) / (d^1 * endpointWeight d)) (Icc 0 Real.pi) := by
    apply lift_cont (A := 2) (by norm_num) (by unfold correctionH; have := g.cont; fun_prop)
    intro d hd
    rw [pow_one,abs_of_nonneg (correctionH_nonneg_of_nonneg (g.pos d hd.1 hd.2).le)]
    exact (correctionH_le_height _).trans (h d hd)
  apply ((h0.add (continuousOn_id.mul (hv.cont g h))).add
    (hf.mul (continuousOn_const (c := massU G v)))).congr
  intro d hd
  rcases hd.1.eq_or_lt with hz|hp
  · subst d
    simp [diag,continuousNormalizedMultiplier]
  have hd' : d ∈ Ioc 0 Real.pi := ⟨hp,hd.2⟩
  have hbase := (weightedBoundary_intervalIntegrable g.cont.measurable hd
    (g.pos d hp hd.2).le (fun s hs => (cap g h s hs).1) (fun s hs => (cap g h s hs).2.1)).1
  let r := 2*correctionH (G d)
  obtain ⟨hi,he⟩ := hv.integral g h hd' r
  have heq : boundary m G d (G d) = boundaryMultiplier G d (G d) +
      1/(4*Real.pi)*(aux G v d + r * mass G v) := by
    unfold boundary boundaryMultiplier
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,← he,← mul_add,← integral_add hbase hi]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ (fun s => ?_)
    dsimp only [v,r,kernelCorrected]
    rw [← phase_cancel m G s]
    ring
  dsimp only [id_eq]
  rw [diag,if_neg hp.ne',heq,continuousNormalizedMultiplier,if_neg hp.ne',continuousSourceRow,
    if_neg hp.ne',sourceDerivativeRow,intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold massU aux mass Sector.μ r
  have hl : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd⟩ hp)
  field_simp [Real.pi_ne_zero]
  ring

#print axioms row_cont
#print axioms diag_cont
end
end VortexM2.Low
