import VortexM2.ContactCells
import VortexM2.WallEnd
import VortexM2.EndpointTailM5To8

open Set MeasureTheory
namespace VortexM2.Cell
open Band Sector Source
noncomputable section
variable {m : ℕ} {a c d t x y : ℝ} {G : ℝ → ℝ}
def Range (d : ℝ) := Icc ((37/50)*d) ((63/50)*d)
def Tiny := Ioc (0:ℝ) (Real.exp (-20))
def lin (m : ℕ) (d : ℝ) := test m d d d
def cost (m : ℕ) (d : ℝ) := ribbon (8/5) (bot m) (top m) (lin m d)
def lowLin (m : ℕ) (d : ℝ) :=
  (block (8/5) (bot m) (lin m d) - cost m d)/(4*Real.pi)
def highLin (m : ℕ) (d : ℝ) :=
  (block (8/5) (top m) (lin m d) + cost m d)/(4*Real.pi)

/-- Uniform pointwise minorants need only be integrated in the source angle.
All tests below refer to the given walls, independently of any fixed point. -/
def Minorant (m : ℕ) (d t : ℝ) :=
  ∃ f : ℝ → ℝ, Integrable f phaseMeasure ∧
    (∀ s, Regular d s → ∀ y ∈ Icc (bot m s) (top m s),
      f s ≤ weight m y * kernelW d t s y) ∧
    (32/25)*d ≤ 1/(4*Real.pi) * ∫ s, f s ∂phaseMeasure

structure Tail (m : ℕ) : Prop where
  flux : Sector.flux m (top m) ≤ 2/3
  lower : ∀ d ∈ Tiny, -tailDStar < lowLin m d / d^2 + 1/8
  upper : ∀ d ∈ Tiny, highLin m d / d^2 + 1/8 < tailDStar
  slope : ∀ d ∈ Tiny, ∀ t ∈ Range d, Minorant m d t

theorem tiny_phase (hd : d ∈ Tiny) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith [hd.2.trans Wall.tail_small,Real.pi_gt_three]⟩

theorem flux_top (hg : G ∈ band m) : flux m G ≤ flux m (top m) := by
  have hu : top m ∈ band m := ⟨⟨(walls m).order, le_rfl⟩,(walls m).Umono⟩
  rw [Source.flux_eq m hg.2.measurable ((walls m).cap hg),
    Source.flux_eq m hu.2.measurable ((walls m).cap hu)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : Integrable (V m) (rect (8/5)) := uint_rectangle _ _
  have hp : ∀ᵐ p ∂rect (8/5), 0 ≤ V m p := by
    have hv : Measurable (V m) := by unfold V weight kernelU kernelN; fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hv)).mpr ?_
    refine ae_of_all _ (fun _ => ?_)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (0:ℝ) (8/5)) measurableSet_Ioc] with y hy
    exact mul_nonneg (Real.exp_pos _).le (kernelU_height_nonneg hy.1)
  apply setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hp)
  exact Filter.Eventually.of_forall fun p h => le_trans h (hg.1.2 p.1)

theorem minorant_bound (hd : d ∈ Tiny) (hg : G ∈ band m) (e : Minorant m d t) :
    32/25*d ≤ boundary m G d t := by
  obtain ⟨f,hf,he,hi⟩ := e
  have hc := (walls m).cap hg
  have hG := hg.2.measurable
  have hu : Integrable (fun s => weight m (G s) * kernelW d t s (G s)) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable d |t| (8/5)).1.mono'
      (((weight_cont m).measurable.comp hG).mul (measurable_kernelW_phase d t hG)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    exact hw ⟨hd.1.le,(tiny_phase hd).2⟩ hs le_rfl (hc s hs.1).1 (hc s hs.1).2.1
  refine hi.trans (mul_le_mul_of_nonneg_left (integral_mono_ae hf hu ?_) (by positivity))
  filter_upwards [regular_ae d] with s hs
  exact he s hs _ ⟨hg.1.1 s,hg.1.2 s⟩

theorem diag (hm : 5 ≤ m) (hd : d ∈ Tiny) (hg : G ∈ band m) (e : Tail m) :
    -(1/8)-tailDStar < H m G d d/d^2 ∧ H m G d d/d^2 < 1/120+tailDStar := by
  have hm' : 1 ≤ m := by omega
  have hb : rate m ≤ 2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (show (5:ℝ) ≤ m by exact_mod_cast hm)
  have hx : d ∈ Icc 0 Real.pi := ⟨hd.1.le,(tiny_phase hd).2⟩
  have hu := compare (test_int m (8/5) d d hx) hg.1.1 hg.1.2
  have he := real_test m hg.2.measurable ((walls m).cap hg) hx d d
  have hl : lowLin m d ≤ potential m G d d - d*flux m G := by
    rw [lowLin,he,one_div,mul_comm (4*Real.pi)⁻¹,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hu.1 (by positivity)
  have hh : potential m G d d - d*flux m G ≤ highLin m d := by
    rw [highLin,he,one_div,mul_comm (4*Real.pi)⁻¹,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hu.2 (by positivity)
  have hv : |(potential m G d d - d*flux m G)/d^2 + 1/8| < tailDStar := by
    rw [abs_lt]
    exact ⟨(e.lower d hd).trans_le (add_le_add_right
      (div_le_div_of_nonneg_right hl (sq_nonneg _)) _),
      lt_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right hh (sq_nonneg _)) _) (e.upper d hd)⟩
  have hf := (flux_bounds hm' hg.2.measurable
    (fun _ hx hy => (interior_height (walls m) hg ⟨hx,hy⟩).1)
    (M := 8/5) (fun x hx => ((walls m).cap hg x hx).2.1)).1.le
  have ha := endpoint_tail_diag_enclosure (rate_pos hm') hb hd.1 hf ((flux_top hg).trans e.flux) hv
  rw [show H m G d d = potential m G d d - d*flux m G +
      flux m G*(d-(1-Real.exp (-(rate m*d)))/rate m) by
    unfold H height weight rate; rw [neg_mul]; ring]
  exact ha

#print axioms diag

end
end VortexM2.Cell
