import VortexM2.SourceBlock
import VortexM2.BandSolution

/-! Enclose the subgraph integral at an arbitrary measurable height between
two walls by two fixed subgraphs and one integral of the negative part. -/
open Set MeasureTheory Filter
namespace VortexM2.Source
open Sector Band
noncomputable section

def negPart (f : Field) (p : ℝ × ℝ) := max (-f p) 0
def ribbon (M : ℝ) (L U : ℝ → ℝ) (f : Field) :=
  block M U (negPart f) - block M L (negPart f)
def after (e : ℝ) (f : Field) : Field := {p : ℝ × ℝ | e < p.1}.indicator f
def test (m : ℕ) (d t β : ℝ) (p : ℝ × ℝ) := W m d t p - 2*β*V m p

variable {m : ℕ} {L U G G' : ℝ → ℝ} {M κ d t β e : ℝ} {f : Field}

theorem test_int (m : ℕ) (M t β : ℝ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (test m d t β) (rect M) :=
  (w_int m M t hd).sub ((uint_rectangle m M).const_mul (2*β))

theorem after_int (e : ℝ) (hi : Integrable f (rect M)) :
    Integrable (after e f) (rect M) :=
  hi.indicator (measurableSet_lt measurable_const measurable_fst)

theorem neg_int (hi : Integrable f (rect M)) : Integrable (negPart f) (rect M) :=
  hi.neg.sup (integrable_const 0)

theorem block_le (hi : Integrable f (rect M)) (h : ∀ p, 0 ≤ f p) (hg : G ≤ G') :
    block M G f ≤ block M G' f := by
  apply setIntegral_mono_set hi.integrableOn (ae_of_all _ h)
  exact Eventually.of_forall fun p hp => le_trans hp (hg p.1)

theorem compare (hi : Integrable f (rect M)) (hl : L ≤ G) (hu : G ≤ U) :
    block M L f - ribbon M L U f ≤ block M G f ∧
    block M G f ≤ block M U f + ribbon M L U f := by
  have hn := neg_int hi
  have hn' (p) : 0 ≤ negPart f p := le_max_right _ _
  have hp (p) : 0 ≤ (f + negPart f) p := by
    rw [Pi.add_apply,negPart]
    linarith [le_max_left (-f p) 0]
  have he (g : ℝ → ℝ) :
      block M g (f + negPart f) = block M g f + block M g (negPart f) :=
    integral_add hi.integrableOn hn.integrableOn
  have ha := block_le (hi.add hn) hp hl
  have hb := block_le (hi.add hn) hp hu
  rw [he,he] at ha hb
  unfold ribbon
  constructor <;> linarith only [ha,hb,block_le hn hn' hl,block_le hn hn' hu]

theorem real_test (m : ℕ) (hG : Measurable G) (hg : Cap G M κ)
    (hd : d ∈ Icc 0 Real.pi) (t β : ℝ) :
    potential m G d t - β*flux m G = 1/(4*Real.pi)*block M G (test m d t β) := by
  have he : block M G (test m d t β) =
      block M G (W m d t) - 2*β*block M G (V m) := by
    have hi : Integrable (V m) (rect M) := uint_rectangle _ _
    unfold block test
    rw [integral_sub (w_int m M t hd).integrableOn (hi.const_mul (2*β)).integrableOn,
      integral_const_mul]
  rw [he,potential_eq m hG hg hd,Source.flux_eq m hG hg]
  ring

theorem block_after (hG : Measurable G) (hg : Cap G M κ) (hi : Integrable f (rect M)) :
    block M G (after e f) = ∫ s in Ioi e, cols G f s ∂phaseMeasure := by
  rw [block_eq hG hg (after_int e hi),← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro s
  by_cases h : e < s
  · rw [indicator_of_mem (show s ∈ Ioi e from h)]
    simp [cols,after,indicator,h]
  rw [indicator_of_not_mem (show s ∉ Ioi e from h)]
  simp [cols,after,indicator,h]

theorem chop (hG : Measurable G) (hg : Cap G M κ) (hi : Integrable f (rect M))
    (he : e ∈ Icc 0 Real.pi) :
    block M G f - block M G (after e f) = ∫ s in (0:ℝ)..e, cols G f s := by
  rw [block_eq hG hg hi,block_after hG hg hi]
  have h := integral_add_compl (μ := phaseMeasure) measurableSet_Ioi (cols_int hG hg hi) (s := Ioi e)
  rw [← h,add_sub_cancel_left,compl_Ioi,phaseMeasure,
    Measure.restrict_restrict measurableSet_Iic,intervalIntegral.integral_of_le he.1]
  have ha : Iic e ∩ Ioc 0 Real.pi = Ioc 0 e := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans he.2⟩⟩
  rw [ha]

#print axioms compare
#print axioms real_test
end
end VortexM2.Source
